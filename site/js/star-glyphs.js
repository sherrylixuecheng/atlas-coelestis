// One optical design for the printed chart, its keys and the immersive field.
const StarGlyphs = (() => {
  const fullTurn = Math.PI * 2;
  const palette=getComputedStyle(document.documentElement);
  const tone=name=>palette.getPropertyValue("--"+name).trim();
  const COL = {starlight:tone("starlight"),gold:tone("brass"),muted:tone("muted")};

  function drawGlyph(ctx, x, y, mag, s, alpha) {
    // s: scale factor in screen px; shapes differ so status never depends on colour alone
    ctx.globalAlpha = alpha;
    if (mag === 0) {
      const r = 2.65*s;
      ctx.fillStyle = glowFill(ctx,x,y,r*6,"rgba(221,185,126,.51)");
      ctx.fillRect(x-r*6,y-r*6,r*12,r*12);
      drawOpticalRays(ctx,x,y,r*5.6,r*.85,"#fff0cf");
      ctx.fillStyle="#fff9e8"; ctx.beginPath();ctx.arc(x,y,r,0,fullTurn);ctx.fill();
    } else if (mag === 1) {
      const r=2.25*s;
      ctx.fillStyle=glowFill(ctx,x,y,r*5,"rgba(153,210,255,.65)");
      ctx.fillRect(x-r*5,y-r*5,r*10,r*10);
      ctx.fillStyle=COL.starlight;ctx.beginPath();ctx.arc(x,y,r,0,fullTurn);ctx.fill();
    } else if (mag === 2) {
      const r = 2.5 * s;
      ctx.strokeStyle = COL.starlight; ctx.lineWidth = Math.max(1, 0.9 * s);
      ctx.beginPath(); ctx.arc(x, y, r, 0, 7); ctx.stroke();
      ctx.fillStyle = COL.starlight; ctx.beginPath(); ctx.arc(x, y, Math.max(0.6, r * 0.32), 0, 7); ctx.fill();
    } else {
      const r = 1.8 * s;
      ctx.globalAlpha = alpha * 0.9;
      ctx.fillStyle = COL.muted; ctx.fillRect(x-r,y-r,2*r,2*r);
    }
    ctx.globalAlpha = 1;
  }
  function glowFill(ctx, x, y, r, c) {
    const g = ctx.createRadialGradient(x, y, 0, x, y, r);
    g.addColorStop(0, c); g.addColorStop(1, "rgba(0,0,0,0)"); return g;
  }
  function glyphCanvas(mag, px) {
    const c = document.createElement("canvas"); const d = window.devicePixelRatio || 1;
    c.width = c.height = px * d; const x = c.getContext("2d"); x.scale(d, d);
    drawGlyph(x, px / 2, px / 2, mag, px / 22, 1); return c;
  }

  function drawOpticalRays(ctx, x, y, length, width, color) {
    ctx.save(); ctx.translate(x, y);
    ctx.fillStyle = glowFill(ctx, 0, 0, length, color);
    for (const [rotation, span] of [[0, 1], [Math.PI / 2, .79], [Math.PI / 4, .46], [Math.PI / 2, .46]]) {
      ctx.rotate(rotation);
      const reach = length * span;
      ctx.beginPath(); ctx.moveTo(-reach, 0);
      ctx.quadraticCurveTo(0, -width, reach, 0);
      ctx.quadraticCurveTo(0, width, -reach, 0);
      ctx.fill();
      width *= .76;
    }
    ctx.restore();
  }

  function drawSelectedStar(ctx, id, x, y, tsec = 0) {
    // Leave the status glyph visible inside the selection rings.
    ctx.lineWidth = 1.2;
    for (const [r, color] of [[10, "#e4c78c"], [16 + 1.4 * Math.sin(tsec * 1.6), "#c9ae787a"]]) {
      ctx.strokeStyle = color;
      ctx.beginPath(); ctx.arc(x, y, r, 0, fullTurn); ctx.stroke();
    }
    ctx.font = "bold 12px Menlo,monospace"; ctx.textAlign = "center"; ctx.textBaseline = "top";
    ctx.lineWidth = 4; ctx.strokeStyle = "#081525"; ctx.fillStyle = "#eee4d1";
    ctx.strokeText(id, x, y + 24); ctx.fillText(id, x, y + 24);
  }
  // Four equal cells with enough room for the full diffraction rays.
  function textureSheet() {
    const sheet = document.createElement("canvas");
    const cell = 128;
    sheet.width = 4 * cell; sheet.height = cell;
    const ctx = sheet.getContext("2d");
    for (let mag = 0; mag < 4; mag++) {
      drawGlyph(ctx,(mag+.5)*cell,cell/2,mag,cell/34,1);
    }
    return sheet;
  }
  return {COL, drawGlyph, glowFill, drawOpticalRays, drawSelectedStar, glyphCanvas, textureSheet};
})();
