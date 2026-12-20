/* Ball Siege - level 1 engine. Pure logic, no DOM. Works in browser + node. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.BallSiege = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  var ARENA = { w: 360, h: 620 };

  var CFG = {
    arena: ARENA,
    king: { x: 180, y: 335, r: 20, hp: 150 },
    budget: 190,
    startCannons: [],
    startWalls: [],
    cannon: { r: 12, hp: 80, cost: 48, fireEvery: 1.1, dmg: 8, bulletSpeed: 400, range: 900 },
    starterWallHp: 45,
    wall: { hp: 80, hpPerPx: 5, thickness: 7, costPerPx: 0.20, minCost: 5, minLen: 26, ballDmg: 15 },
    ball: {
      count: 13, r: 8.5, hp: 30, speed: 70, homing: 24,
      kingDmg: 20, kingHitCost: 99, cannonDmg: 12, wallBounce: 0.88, minSpeed: 34,
      spawnStagger: 0.45, spawnJitter: 0.22,

      clusters: 3, clusterSpread: 0.5
    }
  };

  function mulberry32(a) {
    return function () {
      a |= 0; a = (a + 0x6D2B79F5) | 0;
      var t = Math.imul(a ^ (a >>> 15), 1 | a);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }

  // point where the ray from the king at angle a leaves the arena
  function edgePoint(g, a) {
    var kx = CFG.king.x, ky = CFG.king.y;
    var dx = Math.cos(a), dy = Math.sin(a);
    var t = Infinity;
    if (dx > 1e-6) t = Math.min(t, (ARENA.w - 8 - kx) / dx);
    if (dx < -1e-6) t = Math.min(t, (8 - kx) / dx);
    if (dy > 1e-6) t = Math.min(t, (ARENA.h - 8 - ky) / dy);
    if (dy < -1e-6) t = Math.min(t, (8 - ky) / dy);
    return { x: kx + dx * t, y: ky + dy * t, a: a };
  }

  // balls arrive in a few clusters around the perimeter, so wall placement is a real choice
  function planSpawns(g) {
    var B = CFG.ball, n = B.count, k = Math.max(1, B.clusters || 1);
    var centers = [];
    var tries = 0;
    while (centers.length < k && tries < 400) {
      tries++;
      var a = g.rnd() * Math.PI * 2;
      var ok = true;
      for (var i = 0; i < centers.length; i++) {
        var d = Math.abs(Math.atan2(Math.sin(a - centers[i]), Math.cos(a - centers[i])));
        if (d < Math.PI / k * 0.9) { ok = false; break; }
      }
      if (ok) centers.push(a);
    }
    var plan = [];
    var per = Math.floor(n / centers.length), rem = n % centers.length;
    for (var c = 0; c < centers.length; c++) {
      var cnt = per + (c < rem ? 1 : 0);
      for (var j = 0; j < cnt; j++) {
        var aa = centers[c] + (g.rnd() - 0.5) * 2 * B.clusterSpread;
        plan.push(edgePoint(g, aa));
      }
    }
    // shuffle so the clusters do not all arrive in blocks
    for (var s2 = plan.length - 1; s2 > 0; s2--) {
      var r2 = Math.floor(g.rnd() * (s2 + 1));
      var tmp = plan[s2]; plan[s2] = plan[r2]; plan[r2] = tmp;
    }
    return plan;
  }

  function createGame(seed) {
    var rnd = mulberry32(seed == null ? 12345 : seed);
    var g = {
      cfg: CFG, rnd: rnd,
      phase: 'build', // build | wave | win | lose
      time: 0,
      budget: CFG.budget,
      walls: [],
      cannons: [],
      balls: [],
      bullets: [],
      particles: [],
      spawned: 0,
      killed: 0,
      totalBalls: CFG.ball.count,
      nextSpawnAt: 0,
      king: { x: CFG.king.x, y: CFG.king.y, r: CFG.king.r, hp: CFG.king.hp, maxHp: CFG.king.hp, shake: 0 },
      events: []
    };
    g.spawnPlan = planSpawns(g);
    // starter walls: four short segments ringing the king, gaps left to fill
    CFG.startWalls.forEach(function (w) {
      var a1 = w.a1 * Math.PI / 180, a2 = w.a2 * Math.PI / 180, r = w.r;
      g.walls.push({
        x1: g.king.x + Math.cos(a1) * r, y1: g.king.y + Math.sin(a1) * r,
        x2: g.king.x + Math.cos(a2) * r, y2: g.king.y + Math.sin(a2) * r,
        hp: CFG.starterWallHp, maxHp: CFG.starterWallHp, cost: 0, hit: 0, starter: true
      });
    });
    CFG.startCannons.forEach(function (c) {
      g.cannons.push({ x: c.x, y: c.y, r: CFG.cannon.r, hp: CFG.cannon.hp, maxHp: CFG.cannon.hp, cd: 0, aim: -Math.PI / 2, flash: 0 });
    });
    return g;
  }

  function dist(ax, ay, bx, by) { return Math.hypot(ax - bx, ay - by); }

  function closestPointOnSeg(px, py, x1, y1, x2, y2) {
    var dx = x2 - x1, dy = y2 - y1;
    var len2 = dx * dx + dy * dy;
    var t = len2 === 0 ? 0 : ((px - x1) * dx + (py - y1) * dy) / len2;
    t = Math.max(0, Math.min(1, t));
    return { x: x1 + t * dx, y: y1 + t * dy };
  }

  function wallCost(x1, y1, x2, y2) {
    var len = dist(x1, y1, x2, y2);
    return Math.max(CFG.wall.minCost, Math.round(len * CFG.wall.costPerPx));
  }

  function canPlaceWall(g, x1, y1, x2, y2) {
    var len = dist(x1, y1, x2, y2);
    if (len < CFG.wall.minLen) return { ok: false, reason: 'too short' };
    var cost = wallCost(x1, y1, x2, y2);
    if (cost > g.budget) return { ok: false, reason: 'no budget' };
    // keep walls out of the king and the cannons
    var steps = Math.max(2, Math.round(len / 10));
    for (var i = 0; i <= steps; i++) {
      var t = i / steps, px = x1 + (x2 - x1) * t, py = y1 + (y2 - y1) * t;
      if (dist(px, py, g.king.x, g.king.y) < (CFG.king.buildRadius || g.king.r + 8)) return { ok: false, reason: 'too close to king' };
      for (var c = 0; c < g.cannons.length; c++) {
        if (dist(px, py, g.cannons[c].x, g.cannons[c].y) < g.cannons[c].r + 10) return { ok: false, reason: 'over cannon' };
      }
    }
    return { ok: true, cost: cost, len: len };
  }

  function addWall(g, x1, y1, x2, y2) {
    if (g.phase !== 'build') return { ok: false, reason: 'not building' };
    x1 = Math.max(6, Math.min(ARENA.w - 6, x1)); y1 = Math.max(6, Math.min(ARENA.h - 6, y1));
    x2 = Math.max(6, Math.min(ARENA.w - 6, x2)); y2 = Math.max(6, Math.min(ARENA.h - 6, y2));
    var chk = canPlaceWall(g, x1, y1, x2, y2);
    if (!chk.ok) return chk;
    g.budget -= chk.cost;
    var whp = Math.max(40, Math.round(chk.len * CFG.wall.hpPerPx));
    g.walls.push({ x1: x1, y1: y1, x2: x2, y2: y2, hp: whp, maxHp: whp, cost: chk.cost, hit: 0 });
    return { ok: true, cost: chk.cost };
  }

  function addCannon(g, x, y) {
    if (g.phase !== 'build') return { ok: false, reason: 'not building' };
    if (g.budget < CFG.cannon.cost) return { ok: false, reason: 'no budget' };
    x = Math.max(20, Math.min(ARENA.w - 20, x));
    y = Math.max(20, Math.min(ARENA.h - 20, y));
    if (dist(x, y, g.king.x, g.king.y) < g.king.r + CFG.cannon.r + 4) return { ok: false, reason: 'over king' };
    for (var i = 0; i < g.cannons.length; i++) {
      if (dist(x, y, g.cannons[i].x, g.cannons[i].y) < CFG.cannon.r * 2 + 6) return { ok: false, reason: 'too close' };
    }
    g.budget -= CFG.cannon.cost;
    g.cannons.push({ x: x, y: y, r: CFG.cannon.r, hp: CFG.cannon.hp, maxHp: CFG.cannon.hp, cd: 0, aim: -Math.PI / 2, flash: 0 });
    return { ok: true };
  }

  function startWave(g) {
    if (g.phase !== 'build') return false;
    g.phase = 'wave';
    g.nextSpawnAt = 0.6;
    return true;
  }

  function spawnBall(g) {
    var B = CFG.ball;
    var p = g.spawnPlan[g.spawned] || edgePoint(g, g.rnd() * Math.PI * 2);
    var x = p.x, y = p.y;
    var ang = Math.atan2(g.king.y - y, g.king.x - x);
    ang += (g.rnd() - 0.5) * B.spawnJitter * 2;
    g.balls.push({
      x: x, y: y, vx: Math.cos(ang) * B.speed, vy: Math.sin(ang) * B.speed,
      r: B.r, hp: B.hp, maxHp: B.hp, hit: 0, born: g.time
    });
    g.spawned++;
  }

  function particle(g, x, y, n, color, spd) {
    for (var i = 0; i < n; i++) {
      var a = g.rnd() * Math.PI * 2, s = (0.4 + g.rnd()) * (spd || 70);
      g.particles.push({ x: x, y: y, vx: Math.cos(a) * s, vy: Math.sin(a) * s, life: 0.45 + g.rnd() * 0.3, t: 0, color: color });
    }
  }

  function step(g, dt) {
    if (g.phase !== 'wave') { tickParticles(g, dt); return; }
    g.time += dt;
    var B = CFG.ball, C = CFG.cannon, W = CFG.wall;

    // spawns
    while (g.spawned < g.totalBalls && g.time >= g.nextSpawnAt) {
      spawnBall(g);
      g.nextSpawnAt += B.spawnStagger;
    }

    // cannons
    for (var ci = 0; ci < g.cannons.length; ci++) {
      var c = g.cannons[ci];
      if (c.hp <= 0) continue;
      c.cd -= dt; c.flash = Math.max(0, c.flash - dt * 4);
      var target = null, best = 1e9;
      for (var bi = 0; bi < g.balls.length; bi++) {
        var b0 = g.balls[bi];
        var d = dist(c.x, c.y, b0.x, b0.y);
        if (d < best && d < C.range) { best = d; target = b0; }
      }
      if (target) {
        // lead the shot
        var travel = best / C.bulletSpeed;
        var tx = target.x + target.vx * travel * 0.9, ty = target.y + target.vy * travel * 0.9;
        c.aim = Math.atan2(ty - c.y, tx - c.x);
        if (c.cd <= 0) {
          c.cd = C.fireEvery;
          c.flash = 1;
          g.bullets.push({
            x: c.x + Math.cos(c.aim) * (c.r + 4), y: c.y + Math.sin(c.aim) * (c.r + 4),
            vx: Math.cos(c.aim) * C.bulletSpeed, vy: Math.sin(c.aim) * C.bulletSpeed,
            r: 3.4, dmg: C.dmg, life: 1.6
          });
        }
      }
    }

    // bullets
    for (var i = g.bullets.length - 1; i >= 0; i--) {
      var bu = g.bullets[i];
      bu.x += bu.vx * dt; bu.y += bu.vy * dt; bu.life -= dt;
      var dead = bu.life <= 0 || bu.x < -10 || bu.x > ARENA.w + 10 || bu.y < -10 || bu.y > ARENA.h + 10;
      if (!dead) {
        for (var j = g.balls.length - 1; j >= 0; j--) {
          var b = g.balls[j];
          if (dist(bu.x, bu.y, b.x, b.y) < b.r + bu.r) {
            b.hp -= bu.dmg; b.hit = 1;
            particle(g, bu.x, bu.y, 4, '#ffd166', 60);
            dead = true;
            if (b.hp <= 0) {
              particle(g, b.x, b.y, 14, '#ff6b6b', 110);
              g.balls.splice(j, 1); g.killed++;
            }
            break;
          }
        }
      }
      if (dead) g.bullets.splice(i, 1);
    }

    // balls
    for (var k = g.balls.length - 1; k >= 0; k--) {
      var ball = g.balls[k];
      ball.hit = Math.max(0, ball.hit - dt * 3);

      // weak homing toward the king
      var ang2 = Math.atan2(g.king.y - ball.y, g.king.x - ball.x);
      var spd = Math.hypot(ball.vx, ball.vy) || 1;
      var cur = Math.atan2(ball.vy, ball.vx);
      var diff = Math.atan2(Math.sin(ang2 - cur), Math.cos(ang2 - cur));
      var turn = Math.min(Math.abs(diff), B.homing * dt / Math.max(spd, 1) * spd * 0.02 + 0.6 * dt);
      cur += Math.sign(diff) * turn;
      ball.vx = Math.cos(cur) * spd; ball.vy = Math.sin(cur) * spd;

      ball.x += ball.vx * dt; ball.y += ball.vy * dt;

      // arena edges
      if (ball.x < ball.r) { ball.x = ball.r; ball.vx = Math.abs(ball.vx); }
      if (ball.x > ARENA.w - ball.r) { ball.x = ARENA.w - ball.r; ball.vx = -Math.abs(ball.vx); }
      if (ball.y < ball.r) { ball.y = ball.r; ball.vy = Math.abs(ball.vy); }
      if (ball.y > ARENA.h - ball.r) { ball.y = ARENA.h - ball.r; ball.vy = -Math.abs(ball.vy); }

      // walls
      for (var wi = g.walls.length - 1; wi >= 0; wi--) {
        var w = g.walls[wi];
        var cp = closestPointOnSeg(ball.x, ball.y, w.x1, w.y1, w.x2, w.y2);
        var dd = dist(ball.x, ball.y, cp.x, cp.y);
        if (dd < ball.r + W.thickness / 2) {
          var nx = (ball.x - cp.x) / (dd || 1), ny = (ball.y - cp.y) / (dd || 1);
          if (dd < 0.001) { nx = 0; ny = -1; }
          var dot = ball.vx * nx + ball.vy * ny;
          ball.vx = (ball.vx - 2 * dot * nx) * B.wallBounce;
          ball.vy = (ball.vy - 2 * dot * ny) * B.wallBounce;
          var sp = Math.hypot(ball.vx, ball.vy);
          if (sp < B.minSpeed) { ball.vx = nx * B.minSpeed; ball.vy = ny * B.minSpeed; }
          var push = ball.r + W.thickness / 2 - dd + 0.6;
          ball.x += nx * push; ball.y += ny * push;
          w.hp -= W.ballDmg; w.hit = 1;
          ball.hit = 1;
          particle(g, cp.x, cp.y, 3, '#c9d1d9', 50);
          if (w.hp <= 0) { particle(g, cp.x, cp.y, 10, '#8b949e', 90); g.walls.splice(wi, 1); }
        }
      }

      // cannons
      for (var cc = 0; cc < g.cannons.length; cc++) {
        var cn = g.cannons[cc];
        if (cn.hp <= 0) continue;
        var dc = dist(ball.x, ball.y, cn.x, cn.y);
        if (dc < ball.r + cn.r) {
          var nnx = (ball.x - cn.x) / (dc || 1), nny = (ball.y - cn.y) / (dc || 1);
          var dot2 = ball.vx * nnx + ball.vy * nny;
          ball.vx = (ball.vx - 2 * dot2 * nnx) * 0.9;
          ball.vy = (ball.vy - 2 * dot2 * nny) * 0.9;
          ball.x = cn.x + nnx * (ball.r + cn.r + 0.5); ball.y = cn.y + nny * (ball.r + cn.r + 0.5);
          cn.hp -= B.cannonDmg;
          particle(g, cn.x, cn.y, 4, '#ff9f43', 60);
          if (cn.hp <= 0) {
            particle(g, cn.x, cn.y, 14, '#ff9f43', 110);
            var liveGuns = 0;
            for (var gi = 0; gi < g.cannons.length; gi++) if (g.cannons[gi].hp > 0) liveGuns++;
            if (liveGuns === 0) { g.phase = 'lose'; g.loseReason = 'cannons'; }
          }
        }
      }

      // king
      var dk = dist(ball.x, ball.y, g.king.x, g.king.y);
      if (dk < ball.r + g.king.r) {
        var kx = (ball.x - g.king.x) / (dk || 1), ky = (ball.y - g.king.y) / (dk || 1);
        var dot3 = ball.vx * kx + ball.vy * ky;
        ball.vx = (ball.vx - 2 * dot3 * kx) * 1.12;
        ball.vy = (ball.vy - 2 * dot3 * ky) * 1.12;
        ball.x = g.king.x + kx * (ball.r + g.king.r + 0.6);
        ball.y = g.king.y + ky * (ball.r + g.king.r + 0.6);
        g.king.hp -= B.kingDmg; g.king.shake = 1;
        ball.hp -= B.kingHitCost; ball.hit = 1;
        particle(g, ball.x, ball.y, 8, '#7ee787', 90);
        if (ball.hp <= 0) { particle(g, ball.x, ball.y, 14, '#ff6b6b', 110); g.balls.splice(k, 1); g.killed++; }
        if (g.king.hp <= 0) { g.king.hp = 0; g.phase = 'lose'; }
      }
    }

    tickParticles(g, dt);
    g.king.shake = Math.max(0, g.king.shake - dt * 3);

    if (g.phase === 'wave' && g.spawned >= g.totalBalls && g.balls.length === 0) g.phase = 'win';
  }

  function tickParticles(g, dt) {
    for (var i = g.particles.length - 1; i >= 0; i--) {
      var p = g.particles[i];
      p.t += dt; p.x += p.vx * dt; p.y += p.vy * dt;
      p.vx *= 0.96; p.vy *= 0.96;
      if (p.t >= p.life) g.particles.splice(i, 1);
    }
  }

  return {
    CFG: CFG, ARENA: ARENA, edgePoint: edgePoint, planSpawns: planSpawns,
    createGame: createGame, step: step, addWall: addWall, addCannon: addCannon,
    startWave: startWave, wallCost: wallCost, canPlaceWall: canPlaceWall,
    dist: dist, mulberry32: mulberry32
  };
});
