// Three adjoining bays, in metres. The same geometry serves WebXR and desktop.
const Gallery = (() => {
  const names = ['library','observatory','desk'];
  function hit(targets, origin, direction) {
    let nearest;
    for (const item of targets) {
      const d = direction[item.axis];
      if (Math.abs(d)<1e-6) continue;
      const distance = (item.center[item.axis]-origin[item.axis])/d;
      if (distance<=0 || distance >= (nearest?.distance ?? Infinity)) continue;
      const end = origin.map((v,i)=>v+direction[i]*distance);
      if (end.every((v,i)=>Math.abs(v-item.center[i])<=item.size[i]/2+.001)) nearest={item,distance,end};
    }
    return nearest;
  }
  function create(gl,books,lang,refresh) {
    const tr = (zh,en)=>lang==='zh'?zh:en;
    const canvas=document.createElement('canvas');
    canvas.width=canvas.height=2048;
    const c=canvas.getContext('2d'), vertices=[], targets=[];
    const program=gl.createProgram();
    function shader(type,source) {
      const s=gl.createShader(type);
      gl.shaderSource(s,source); gl.compileShader(s);
      if(!gl.getShaderParameter(s,gl.COMPILE_STATUS)) throw Error(gl.getShaderInfoLog(s));
      gl.attachShader(program,s); gl.deleteShader(s);
    }
    shader(gl.VERTEX_SHADER,`
      attribute vec3 p; attribute vec2 uv; attribute float shade;
      uniform mat4 projection, view; uniform vec3 eye;
      varying vec2 tex; varying float light; varying vec3 world;
      void main(){
        vec4 local=view*vec4(p-eye,1.);
        gl_Position=projection*local;
        world=p;tex=uv; light=shade*(1.-.55*smoothstep(2.,10.,length(local.xyz)));
      }`);
    shader(gl.FRAGMENT_SHADER,`
      precision mediump float; varying vec2 tex; varying float light; varying vec3 world;
      uniform sampler2D surface;
      void main(){
        vec3 pigment=texture2D(surface,tex).rgb;
        float distanceToWick=length(world-vec3(7.,-.23,-1.65));
        float pool=1./(1.+distanceToWick*distanceToWick*3.);
        float glow=1.-smoothstep(.0,.105,distanceToWick);
        vec3 tint=vec3(.83,.85,.96)+vec3(.77,.44,.16)*pool;
        float lightFalloff=1.-.36*smoothstep(1.,3.,abs(mod(world.x+3.,6.)-3.));
        gl_FragColor=vec4(pigment*light*tint*lightFalloff+vec3(1.,.62,.17)*glow,1.);
      }`);
    gl.linkProgram(program);
    if(!gl.getProgramParameter(program,gl.LINK_STATUS)) throw Error(gl.getProgramInfoLog(program));
    const attr=['p','uv','shade'].map(k=>gl.getAttribLocation(program,k));
    const uniform=k=>gl.getUniformLocation(program,k);
    const projection=uniform('projection'), view=uniform('view'), eye=uniform('eye');
    const buffer=gl.createBuffer(), texture=gl.createTexture();
    let disposed=false;
    function upload() {
      gl.bindTexture(gl.TEXTURE_2D,texture);
      gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,gl.RGBA,gl.UNSIGNED_BYTE,canvas);
      gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR_MIPMAP_LINEAR);
      gl.generateMipmap(gl.TEXTURE_2D);
    }
    const panels=[];
    for(const [i,file] of ['observatory','bibliotheca-hall'].entries()) {
      const y=i*620;
      panels.push([0,y,1024,620]);
      c.fillStyle='#152337'; c.fillRect(0,y,1024,620);
      const img=new Image();
      img.onload=()=>{
        if(disposed)return;
        const scale=Math.max(1024/img.width,620/img.height);
        c.save();c.beginPath();c.rect(0,y,1024,620);c.clip();
        c.drawImage(img,(1024-img.width*scale)/2,y+(620-img.height*scale)/2,img.width*scale,img.height*scale);
        c.restore();upload();refresh?.();
      };
      img.src='assets/'+file+'.webp';
    }
    // The unused lower-left panel holds a hand-plotted night window.
    const windowPanel=[0,1240,1024,800];
    c.save(); c.translate(0,1240);
    const night=c.createRadialGradient(260,240,20,345,230,650);
    night.addColorStop(0,'#5b7488');night.addColorStop(.38,'#1c354f');night.addColorStop(1,'#060c1a');
    c.fillStyle=night;c.fillRect(0,0,1024,800);
    let seed=1687;
    const rand=()=>((seed=Math.imul(1664525,seed)+1013904223>>>0)/4294967296);
    for(let j=0;j<1800;j++){
      const x=rand()*1024,y=rand()*800,r=rand()**6*2+.4;
      c.fillStyle=j%3?'#acc5da9a':'#ebd499ab';c.fillRect(x,y,r,r);
      if(j%67===0){c.fillRect(x-5,y,11,1);c.fillRect(x,y-6,1,13);}
    }
    c.fillStyle='#ffedbd';c.beginPath();c.arc(240,244,56,0,Math.PI*2);c.fill();
    c.fillStyle='#3e566d';c.beginPath();c.arc(263,228,54,0,Math.PI*2);c.fill();
    c.strokeStyle='#0b0f1b';c.lineWidth=14;
    for(let j=0;j<5;j++){
      const x=104+204*j;
      c.beginPath();c.moveTo(x-101,800);c.lineTo(x-101,245);
      c.quadraticCurveTo(x-98,130,x,55);c.quadraticCurveTo(x+98,130,x+101,245);
      c.lineTo(x+101,800);c.stroke();
    }
    for (const y of [398,620])c.fillRect(0,y,1024,8);
    c.restore();
    let slot=0;
    function material(color,label='',paper=false) {
      const x=1024+slot%2*512,y=Math.floor(slot++/2)*64;
      c.save();c.translate(0,y);c.scale(1,2/3);c.translate(0,-y);c.beginPath();c.rect(x,y,512,96);c.clip();
      const grad=c.createLinearGradient(0,y,0,y+96);
      grad.addColorStop(0,color);grad.addColorStop(1,'#120e17');
      c.fillStyle=paper?color:grad;c.fillRect(x,y,512,96);
      for(let i=0;i<140;i++){
        c.fillStyle=i%2?'#f8d0880b':'#0b08131c';
        c.fillRect(x+(i*127)%512,y+(i*47)%96,60,1);
      }
      if(!label && !paper){
        for(let n=0;n<75;n++){
          c.strokeStyle=n%2?'#ffdfa610':'#0d020a32';c.lineWidth=rand()*1.8;
          c.beginPath();const v=y+rand()*95;c.moveTo(x,v);c.bezierCurveTo(x+180,v-6,x+310,v+9,x+512,v);c.stroke();
        }
      }
      if(label){
        c.strokeStyle='#b59357';c.lineWidth=2;c.strokeRect(x+6,y+6,500,84);
        c.fillStyle='#ffdf9f';c.textAlign='center';c.font='36px Georgia, Songti SC, serif';
        c.fillText(label,x+256,y+61,470);
      }
      c.restore();return [x,y,512,64];
    }
    const wood=material('#69412b'),oak=material('#392427'),gold=material('#d39c51'),wall=material('#233448');
    const page=material('#dfbd81','',true),red=material('#722f28'),blue=material('#293d55');
    const brass=material('#d69d50','',true);
    function quad(center,u,v,mat,shade=1,action) {
      const [x,y,w,h]=mat;
      for(const [a,b] of [[0,0],[1,0],[0,1],[1,0],[1,1],[0,1]]) {
        vertices.push(...center.map((n,i)=>n+(a-.5)*u[i]+(.5-b)*v[i]),
          (x+2+a*(w-4))/2048,(y+2+b*(h-4))/2048,shade);
      }
      const axis=center.findIndex((_,i)=>!u[i]&&!v[i]);
      if(axis>=0 && (action || Math.hypot(...u)>2)) targets.push({center,axis,size:u.map((n,i)=>Math.abs(n)+Math.abs(v[i])),action});
    }
    function front(x,y,z,w,h,m,action) {quad([x,y,z],[w,0,0],[0,h,0],m,1,action);}
    function box(x,y,z,w,h,d,m) {
      front(x,y,z+d/2,w,h,m);
      front(x,y,z-d/2,-w,h,m);
      for(const sign of [-1,1]) {
        quad([x+sign*w/2,y,z],[0,0,d],[0,h,0],m,.68);
        quad([x,y+sign*h/2,z],[w,0,0],[0,0,d],m,sign===1?1.25:.45);
      }
    }
    const titles=[tr('藏书阁','Bibliotheca'),tr('观象台','Observatory'),tr('私人书房','Study')];
    const signs=titles.map(t=>material('#302022',t));
    const sky=material('#172d48',tr('✦  返回星空','✦  Return to sky'));
    for(let i=0;i<3;i++){
      const x=(i-1)*6;
      front(x,.56,-3,6,4.32,wall);
      front(x,.56,3,-6,4.32,wall);
      quad([x,2.7,0],[6,0,0],[0,0,6],oak);
      for(let a=0;a<10;a++) for(let b=0;b<10;b++)
        quad([x-2.7+a*.6,-1.59,-2.7+b*.6],[.6,0,0],[0,0,.6],(a+b)%2?wood:oak,.78);
      for(const z of [-2.92,2.92]) for(const y of [-1.38,1.96,2.25]) box(x,y,z,6,.17,.16,wood);
      front(x,1.64,-2.85,2,.375,signs[i],names[i]);
      front(x,.2,2.97,-4.6,2.65,panels[i===0?1:0]);
      front(x,-.32,2.94,-1.8,.34,sky,'sky');
      for(const j of [-1,1]) {
        const next=i+j;
        if(next<0||next>2) {
          quad([x+3*j,.56,0],[0,0,6],[0,4.32,0],wall);
          quad([x+2.99*j,.1,0],[0,0,-j*4.5],[0,2.7,0],panels[1]);
        } else {
          quad([x+j*2.96,.65,0],[0,0,j*1.96],[0,.38,0],signs[next],1,{bay:next});
        }
      }
    }
    for(const x of [-3,3]){
      box(x,2.04,0,.42,1.3,6,wood);
      for(const j of [-1,1]){
        box(x,0,j*2.15,.26,3.2,1.7,wall);
        box(x,.06,j*1.28,.36,3.3,.36,wood);
        for(const y of [-1.38,1.22,1.4])box(x,y,j*1.28,.46,.13,.46,gold);
      }
    }
    for(const x of [0,6]){
      front(x,.1,-2.95,4.58,2.65,x===0?windowPanel:panels[0]);
      for(const sign of [-1,1]) {
        const column=x+sign*2.26;
        for(let f=-2;f<=2;f++)box(column+f*.04,.08,-2.66,.029,2.72,.12,f%2?oak:wood);
        for(const y of [-1.26,1.34])box(column,y,-2.62,.41,.08,.28,gold);
      }
      for(const j of [-1,1]) {
        box(x+j*2.35,.1,-2.86,.16,2.93,.2,wood);
        box(x,.1+j*1.36,-2.86,4.8,.08,.16,gold);
      }
    }
    // Repeated ribs and carved mouldings give the bays a vaulted silhouette.
    for (const x of [-8.8,-6,-3,0,3,6,8.8]) {
      for (let j=0;j<20;j++) {
        const a=Math.PI*j/20, b=Math.PI*(j+1)/20;
        const z1=2.75*Math.cos(a), z2=2.75*Math.cos(b);
        const y1=1.85+.78*Math.sin(a), y2=1.85+.78*Math.sin(b);
        quad([x,(y1+y2)/2,(z1+z2)/2],[.11,0,0],[0,y2-y1,z2-z1],wood,.8);
      }
    }
    // Brass armillary above a turned plinth.
    for(const [y,w,h] of [[-1.46,1.15,.26],[-1,.38,.8],[-.63,.9,.1]])box(0,y,-1.86,w,h,w,wood);
    for(const tilt of [0,.79,1.34]){
      for(let j=0;j<96;j++){
        const a=j*Math.PI/48, r=.69;
        quad([r*Math.cos(a),.12+r*Math.sin(a)*Math.cos(tilt),-1.86+r*Math.sin(a)*Math.sin(tilt)],
          [-.05*Math.sin(a),.05*Math.cos(a)*Math.cos(tilt),.05*Math.cos(a)*Math.sin(tilt)],
          [.022*Math.cos(a),.022*Math.sin(a)*Math.cos(tilt),.022*Math.sin(a)*Math.sin(tilt)],brass);
      }
    }
    // Graduated ticks and a central spindle catch the warm light.
    for(let j=0;j<48;j++) {
      const a=j*Math.PI/24, r=.69, length=j%6===0?.09:.045;
      quad([r*Math.cos(a),.12+r*Math.sin(a),-1.855],
        [length*Math.cos(a),length*Math.sin(a),0],
        [-.012*Math.sin(a),.012*Math.cos(a),0],gold,1.2);
    }
    box(0,.12,-1.86,.026,1.48,.026,brass);
    // A gilt raised sphere, with curved bands cut at the same centre as the rings.
    for(let i=0;i<24;i++){
      const t=(i+.5)/24*Math.PI;
      front(0,.12+.115*Math.cos(t),-1.735,Math.sin(t)*.23,.017,i<10?brass:gold);
    }
    front(0,-.84,-1.36,1.18,.23,material('#172939',tr('星河年鉴','Almanac')),'almanac');
    front(0,1.07,-2.7,1.64,.31,sky,'sky');
    for(const j of [-1,1])front(j*1.84,-.34,-2.2,1.28,.26,signs[1+j],{bay:1+j});
    // Real catalogue volumes are bound to the same IDs as the reader.
    box(-6,-.05,-2.78,5,2.95,.34,oak);
    const volumes=[];
    let shelf=0;
    for(let row=0;row<4;row++){
      const y=1.05-row*.7;
      box(-6,y-.34,-2.55,5,.09,.65,wood);
      for(let j=0;j<12;j++){
        const k=row*12+j,x=-8.2+j*.4,h=.49+.09*Math.sin(k*71)**2;
        const m=[red,wood,blue,oak][(k*7+row)%4];
        box(x,y-.29+h/2,-2.45,.37,h,.41,m);
        for(const a of [.06,h-.06])front(x,y-.29+a,-2.24,.35,.016,brass);
        for(const side of [-1,1]) {
          front(x+side*.157,y-.29+h/2,-2.239,.006,h-.07,brass);
          for(const v of [.033,h-.034])front(x+side*.13,y-.29+v,-2.238,.025,.012,brass);
        }
        const label=material('#462e25',books[k]?.id);
        front(x,y-.04,-2.235,.36,.16,label);
        const target={center:[x,y-.04,-2.23],axis:2,size:[.37,h,0],action:books[k] && {book:books[k].id}};
        targets.push(target); volumes.push({label,target});
      }
    }
    // Raised shelf edges, uprights, and small carved brass lozenges.
    for(const x of [-8.5,-7.25,-6,-4.75,-3.5]) {
      box(x,-.05,-2.48,.09,2.95,.25,wood);
      for(let y=-1.25;y<1.4;y+=.22)
        front(x,y,-2.34,.045,.065,gold);
    }
    for(let row=0;row<4;row++) {
      const y=.71-row*.7;
      box(-6,y,-2.19,5,.035,.07,gold);
    }
    if(books.length>48){
      for(const j of [-1,1])front(-6+j*1.6,1.66,-2.23,1.2,.26,
        material('#422b21',j<0?tr('‹ 上一架','‹ Previous'):tr('下一架 ›','Next ›')),{step:j});
    }
    function pageShelf(step){
      const count=Math.ceil(books.length/48);
      shelf=(shelf+step+count)%count;
      for(const [i,{label,target}] of volumes.entries()){
        const [x,y,w,h]=label, book=books[shelf*48+i];
        target.action=book && {book:book.id};
        c.fillStyle='#2d1a18';c.fillRect(x,y,w,h);
        if(!book)continue;
        c.strokeStyle='#bb9056';c.strokeRect(x+6,y+4,w-12,h-8);
        c.fillStyle='#ffdfa8';c.font='bold 51px Georgia';c.textAlign='center';
        c.save();c.translate(x+w/2,y+49);c.scale(1.95,1);c.fillText(book.id,0,0,(w-20)/1.95);c.restore();
      }
      upload();if(step)refresh?.();
    }
    for(const x of [4.8,7.2]) for(const z of [-1,-2])box(x,-1.12,z,.13,.94,.13,wood);
    box(6,-.67,-1.5,2.85,.14,1.45,wood);
    for(const j of [-1,1])quad([6+j*.32,-.55,-1.4],[.62,j*.08,0],[0,.12,-.79],page);
    // Candle, wax and a small stack of papers on the writing table.
    box(7,-.56,-1.65,.26,.07,.26,gold);
    box(7,-.425,-1.65,.11,.27,.11,page);
    box(7,-.34,-1.65,.045,.08,.045,gold);
    box(7,-.255,-1.65,.022,.086,.022,brass);
    for(const j of [-1,1])for(let row=0;row<10;row++){
      const len=.32+rand()*.16, z=-1.66+row*.061;
      const y=-.55+.12*(-1.4-z)/.79;
      quad([6+j*.32,y+.004,z],[len,j*.08*len/.62,0],[0,0,.006],oak,.9);
    }
    box(5.15,-.56,-1.75,.55,.06,.42,red);
    box(5.15,-.51,-1.75,.48,.035,.38,page);
    front(6,-.67,-.76,1.1,.21,material('#392021',tr('打开手记','Open notebook')),'desk');
    for(const i of [0,2]){
      front((i-1)*6,i===2?.94:-1.16,-1.97,1.48,.3,signs[1],{bay:1});
    }
    gl.bindBuffer(gl.ARRAY_BUFFER,buffer);gl.bufferData(gl.ARRAY_BUFFER,new Float32Array(vertices),gl.STATIC_DRAW);
    pageShelf(0);
    function draw(p,v,position) {
      gl.useProgram(program);gl.bindBuffer(gl.ARRAY_BUFFER,buffer);
      gl.bindTexture(gl.TEXTURE_2D,texture);
      gl.uniformMatrix4fv(projection,false,p);gl.uniformMatrix4fv(view,false,v);gl.uniform3fv(eye,position);
      attr.forEach((a,i)=>{gl.enableVertexAttribArray(a);gl.vertexAttribPointer(a,[3,2,1][i],gl.FLOAT,false,24,[0,12,20][i]);});
      gl.drawArrays(gl.TRIANGLES,0,vertices.length/6);
    }
    return {draw,pageShelf,hit:(o,d)=>hit(targets,o,d),dispose(){
      disposed=true;gl.deleteProgram(program);gl.deleteBuffer(buffer);gl.deleteTexture(texture);
    }};
  }
  return {create,hit,names};
})();
