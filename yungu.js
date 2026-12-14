import * as T from './art/three.module.min.js';
const colors=fetch('./art/traveler.rgb?v=4bd7ed150f50').then(r=>{if(!r.ok)throw Error('角色材质未能载入');return r.arrayBuffer()}).then(b=>new Uint8Array(b));
const photo={"paving":"./art/paving.jpg?v=e129ee6b59b6","crack":"./art/crack.jpg?v=abcc7b0e34be","ground":"./art/ground.jpg?v=50a4dda30875","masonry":"./art/masonry.jpg?v=7a3f88bcdf20","bark":"./art/bark.jpg?v=dea0ece8e153","rust":"./art/rust.jpg?v=6bb9ede80978","fabric":"./art/fabric.jpg?v=7e9e1d6566d1","pavingN":"./art/pavingN.jpg?v=26c09320b337","crackN":"./art/crackN.jpg?v=1d4174d0f4dc","groundN":"./art/groundN.jpg?v=9c3a0200e02c","masonryN":"./art/masonryN.jpg?v=ead99715fadf","barkN":"./art/barkN.jpg?v=ae3f3ebb2fc3","rustN":"./art/rustN.jpg?v=9c9bb22e4e43","fabricN":"./art/fabricN.jpg?v=506a0b7650c2","sky":"./art/sky.jpg?v=62676cbae676"};

// ---- 00-base.js ----
'use strict';
// 云谷 · coordinates in metres, X east, Z south, Y up.
const $=id=>document.getElementById(id), V=(x=0,y=0,z=0)=>new T.Vector3(x,y,z);
const {sin,cos,atan2,PI,sqrt,hypot,abs,min,max,round,floor,pow,exp}=Math,TAU=PI*2;
const clamp=(x,a=0,b=1)=>min(b,max(a,x)),mix=(a,b,t)=>a+(b-a)*t,
 wrap=a=>atan2(sin(a),cos(a)), smooth=x=>{x=clamp(x);return x*x*(3-2*x)},
 approach=(a,b,r,dt)=>mix(a,b,1-exp(-r*dt)),approachAngle=(a,b,r,dt)=>a+wrap(b-a)*(1-exp(-r*dt));
function rng(n){return ()=>{n=(n+0x6D2B79F5)|0;let x=n;x=Math.imul(x^x>>>15,x|1);x^=x+Math.imul(x^x>>>7,x|61);return ((x^x>>>14)>>>0)/4294967296}}
let random=rng(1949);
const rd=(a=0,b=1)=>mix(a,b,random()),pick=a=>a[floor(rd(0,a.length))], choose=p=>random()<p;
function rgb(n,f=1){return [(n>>16&255)/255*f,(n>>8&255)/255*f,(n&255)/255*f]}
const tint=(n,f)=>{let c=rgb(n,255*f);return (clamp(round(c[0]),0,255)<<16)|(clamp(round(c[1]),0,255)<<8)|clamp(round(c[2]),0,255)};
const colorV=n=>V(...rgb(n)),dist=(a,b)=>hypot(a.x-b.x,a.z-b.z),xz=(x,z,y=0)=>({x,z,y});
const scene=new T.Scene(),cam=new T.PerspectiveCamera(60,1,.148,2130);
const world=new T.Group(),surface=new T.Group(),under=new T.Group(),details=new T.Group(),actors=new T.Group(),effects=new T.Group();
scene.add(world,actors,effects);world.add(surface,under,details);under.visible=false;
let render,hero,phase='loading',clockTime=0,atTime=0,level=0,forcedLow=false;
let mats,live=null,interior=null;
const blank=new T.Matrix4(),up=V(0,1,0),Z=V(0,0,1),X=V(1,0,0);
const FORM={raw:0,stone:1,tile:2,grass:3,metal:4,glass:5,window:6,wood:7,bark:8,lit:9,leaf:10,reed:11,gem:12,cloth:13,asphalt:14,moss:15,porcelain:16};
const geometries=new Map(),G=(id,f)=>{if(!geometries.has(id))geometries.set(id,f());return geometries.get(id)};
const cube=()=>G('box',()=>new T.BoxGeometry()),orb=(s=1)=>G('o'+s,()=>new T.IcosahedronGeometry(1,s)),cylinder=(n=10,ratio=1)=>G('c'+n+ratio,()=>new T.CylinderGeometry(ratio,1,1,n)),hoop=(tube=.03,n=36)=>G('t'+tube+'_'+n,()=>new T.TorusGeometry(1,tube,6,n));
function tapered(n,r){return G('p'+n+'_'+r,()=>{let g=new T.CylinderGeometry(r,1,1,n,1,false);g.computeVertexNormals();return g})}
function polygonGeo(v,ix,uv){
 const g=new T.BufferGeometry();g.setAttribute('position',new T.Float32BufferAttribute(v,3));if(ix)g.setIndex(ix);
 if(uv)g.setAttribute('uv',new T.Float32BufferAttribute(uv,2));g.computeVertexNormals();return g
}
const groups=new Map(),chunks=[],signs=[],glimmers=[],blocks=[],decks=[],ramps=[],points=[],sites=[],zones=[],paths=[],drawings=[],bridges=[],seats=[],foliage=[],birds=[],pulses=[];
let roomBatch=null;
let target=surface,range=0,originX=0,originZ=0,angle=0,groundY=0,scope='',stack=[];
const xyz=(x,y,z)=>V(originX+x*cos(angle)+z*sin(angle),groundY+y,originZ+z*cos(angle)-x*sin(angle));
function frame(x,z,r,fn,y=0){
 const a=[originX,originZ,angle,groundY],p=xyz(x,y,z);originX=p.x;originZ=p.z;angle+=r;groundY=p.y;
 fn();[originX,originZ,angle,groundY]=a
}
function near(d,fn){let old=range;range=d;fn();range=old}
function inLayer(layer,fn){let last=target;target=layer;fn();target=last}
function rot(y=0,x=0,z=0){return new T.Quaternion().setFromEuler(new T.Euler(x,y,z,'YXZ'))}
const helper=new T.Matrix4();
function batch(geo,p,q,w,h,d,c,m='stone',factor=1){
 if(roomBatch)range=0;
 const cell=range===0?129:range<105?56:range<210?89:148;
 const id=[target.id,geo.id,range,floor(p.x/cell),floor(p.z/cell)].join(':');
 let b=groups.get(id);
 if(!b){b={geo,parent:target,r:range,mat:[],tints:[],params:[]};groups.set(id,b)}
 helper.compose(p,q,V(w,h,d));b.mat.push(...helper.elements);b.tints.push(...rgb(c,factor));
 b.params.push(FORM[m]??m,w,h,d)
}
function box(x,y,z,w,h,d,c,m='stone',a=0,rx=0,rz=0,f=1){
 batch(cube(),xyz(x,y,z),rot(angle+a,rx,rz),w,h,d,c,m,f)
}
function oval(x,y,z,w,h,d,c,m='stone',a=0,rx=0,rz=0,s=1,f=1){
 batch(orb(s),xyz(x,y,z),rot(angle+a,rx,rz),w,h,d,c,m,f)
}
function cyl(x,y,z,r,h,c,m='metal',n=12,ratio=1,a=0,rx=0,rz=0){
 batch(cylinder(n,ratio),xyz(x,y,z),rot(angle+a,rx,rz),r,h,r,c,m)
}
function ring(x,y,z,r,t,c,m='metal',rx=PI/2,ry=0,rz=0,n=48){
 batch(hoop(t,n),xyz(x,y,z),rot(angle+ry,rx,rz),r,r,r,c,m)
}
function rod(a,b,r,c,m='metal',ratio=1,n=7){
 const p=xyz(...a),end=xyz(...b),v=end.clone().sub(p),h=v.length();
 if(h<.0001)return;
 batch(cylinder(n,ratio),p.lerp(end,.5),new T.Quaternion().setFromUnitVectors(up,v.normalize()),r,h,r,c,m)
}
function line(a,b,w,h,c,m='metal'){
 const p=xyz(...a),end=xyz(...b),v=end.clone().sub(p);
 batch(cube(),p.lerp(end,.5),rot(atan2(v.x,v.z),-atan2(v.y,hypot(v.x,v.z))),w,h,v.length(),c,m)
}
function bake(){
 for(let b of groups.values()){
  const count=b.mat.length/16;
  const g=new T.BufferGeometry();g.setIndex(b.geo.index);
  for(let name of Object.keys(b.geo.attributes))g.setAttribute(name,b.geo.attributes[name]);
  g.setAttribute('finish',new T.InstancedBufferAttribute(new Float32Array(b.params),4));
  const o=new T.InstancedMesh(g,mats.solid,count);
  o.instanceMatrix.array.set(b.mat);o.instanceColor=new T.InstancedBufferAttribute(new Float32Array(b.tints),3);
  o.computeBoundingSphere();o.userData.r=b.r;o.userData.temporary=!!roomBatch;b.parent.add(o);
  if(b.r)chunks.push(o)
 }
 groups.clear()
}
function solid(g,c,m='stone',parent=target,f=1){
 const o=new T.Mesh(g,paint(c,m,f));parent.add(o);return o
}
function paint(c,m='stone',f=1){
 const key=[c,m,f].join(':');if(!mats.lib.has(key))mats.lib.set(key,solidMaterial(false,c,m,f));return mats.lib.get(key)
}
const collisionIndex=new Map();
function indexBlock(b){
 let extent=abs(b.ca)*b.w+abs(b.sa)*b.d,extz=abs(b.sa)*b.w+abs(b.ca)*b.d;
 for(let i=floor((b.x-extent-1)/8);i<=floor((b.x+extent+1)/8);i++)
 for(let j=floor((b.z-extz-1)/8);j<=floor((b.z+extz+1)/8);j++){
  const k=i*4096+j;let s=collisionIndex.get(k);if(!s)collisionIndex.set(k,s=[]);s.push(b);if(roomBatch)roomBatch.members.push([s,b])
 }
}
const around=(x,z)=>collisionIndex.get(floor(x/8)*4096+floor(z/8))||[];
function rect(x,z,w,d,a=0){
 const p=xyz(x,0,z);a+=angle;return {x:p.x,z:p.z,w:w/2,d:d/2,ca:cos(a),sa:sin(a),a}
}
function block(x,z,w,d,lo=0,hi=6,a=0,flag=''){
 const b={...rect(x,z,w,d,a),lo:lo+groundY,hi:hi+groundY,flag,area:target,scope};
 if(!roomBatch)blocks.push(b);indexBlock(b);return b
}
function wall(x,y,z,w,h,d,c,m='stone',a=0){
 box(x,y,z,w,h,d,c,m,a);return block(x,z,w,d,y-h/2,y+h/2,a)
}
function deck(x,z,w,d,y,a=0){decks.push({...rect(x,z,w,d,a),y:y+groundY,area:target})}
function includes(b,x,z,r=0){let u=x-b.x,v=z-b.z;return abs(b.ca*u-b.sa*v)<=b.w+r&&abs(b.sa*u+b.ca*v)<=b.d+r}
function pad(x,z,w,d,c=0xa49b8c,m='tile',a=0,y=.018){
 if(!roadsLaid&&target===surface&&!roomBatch&&abs(groundY+y)<.12)surveyGrade(x,z,w,d,c,m,a,y);
 else box(x,y-.07,z,w,.14,d,c,m,a)
}
function poi(type,id,title,x,z,desc='',y=0,extra={}){
 const p={...extra,type,id,title,desc,pos:xyz(x,y,z),area:target,scope};points.push(p);return p
}
function ember(id,title,x,z,y=0){
 const p=poi('ember',id,title,x,z,'',y);
 cyl(x,y+.12,z,.68,.22,0x353236,'stone',12,.82);cyl(x,y+.27,z,.51,.1,0xb8884c,'metal',12,.95);
 for(let i=0;i<9;i++){
  const a=i*TAU/9;rod([x+sin(a)*.26,y+.25,z+cos(a)*.26],[x+sin(a)*.49,y+.51+.09*sin(i*4),z+cos(a)*.49],.066,0x9a7447,'metal',.25)
 }
 ring(x,y+.32,z,.39,.045,0xffcd65,'lit');glow(x,y+.9,z,2.7,0xff8c23,.75);return p
}
function note(id,name,x,z,desc,y=0,extra={}){return poi('page',id,name,x,z,desc,y,extra)}
function site(id,name,x,z,r,desc='',kind='landmark',h=0){
 const p=xyz(x,h,z),s={id,name,pos:p,r,desc,kind,area:target};sites.push(s);return s
}
function glow(x,y,z,size,c,opacity=.6){
 const record={p:xyz(x,y,z),size,c,opacity,area:target};
 if(roomBatch)roomBatch.lights.push(record);else glimmers.push(record)
}
function makeCanvas(w,h){const c=document.createElement('canvas');c.width=w;c.height=h;return c}
function texture(c){
 let t=new T.CanvasTexture(c);t.anisotropy=4;t.colorSpace=T.NoColorSpace;return t
}
function sign(x,y,z,w,h,text,sub='',a=0,fg='#ffe6aa',bg='#1b2a2e',edge=true){
 signs.push({p:xyz(x,y,z),a:angle+a,w,h,text,sub,fg,bg,edge,area:target,r:range||min(210,55+13*w)})
}
function plaque(x,z,text,sub,a=0,w=3.45,h=1.12){
 frame(x,z,a,()=>{
  wall(0,.85,0,w+.1,1.7,.26,0x343c3d,'stone');
  sign(0,1,.135,w,h,text,sub);
  box(0,1.72,0,w+.13,.05,.29,0xdca762,'metal')
 })
}
function mapShape(type,x,z,w,d,r=0,id=''){
 const p=xyz(x,0,z);drawings.push({type,x:p.x,z:p.z,w,d,a:angle+r,id,layer:target===under?1:0})
}
function street(x,z,X,Z,w=5,c=0x948b7e,m='tile',y=.016){
 const a=atan2(X-x,Z-z),len=hypot(X-x,Z-z);
 pad((x+X)/2,(z+Z)/2,w,len+.5,c,m,a,y);paths.push({a:xyz(x,0,z),b:xyz(X,0,Z),w,area:target})
}
function groundShadow(x,z,w,d,opacity=.5,y=.047,angle0=0){
 if(roomBatch)return;
 shadows.push({p:xyz(x,y,z),w,d,opacity,angle:angle0+angle,area:target})
}
const shadows=[];



// ---- 01-shaders.js ----
// Forward renderer. Lighting colours are authored in display space.
const U={},uni=(id,v)=>U[id]={value:v};
const shaderHead=`
uniform float uTime,uNight,uDusk,uMist,uBasement,uMirror;
uniform vec3 sunlight,skyLow,skyHigh,dayLight,haze,walker;
uniform sampler2D grainMap;
float hash(vec2 p){
 vec3 p3=fract(vec3(p.xyx)*vec3(.1031,.1030,.0973));
 p3+=dot(p3,p3.yzx+33.33);return fract((p3.x+p3.y)*p3.z);
}
float noise(vec2 p){return texture2D(grainMap,(p+.5)/512.).r;}
float fbm(vec2 p){
 mat2 r=mat2(1.66,1.26,-1.25,1.67);float s=noise(p)*.48;p=r*p;
 s+=noise(p)*.26;p=r*p;s+=noise(p)*.145;p=r*p;s+=noise(p)*.075;
 return s+noise(r*p)*.04;
}
vec3 fogged(vec3 c,vec3 p,float d){
 float h=exp(-.012*max(0.,p.y+cameraPosition.y-5.));
 float f=1.-exp(-d*uMist*(.27+h*.73)*smoothstep(0.,39.,d));
 float lowFog=1.-smoothstep(.2,15.5,p.y);
 float wisp=noise((p.xz+vec2(.26,.17)*uTime)*.038);
 float g=pow(max(0.,dot(normalize(p-cameraPosition),sunlight)),5.);
 f+=lowFog*smoothstep(28.,149.,d)*(.06+.187*wisp)*(1.-f);
 vec3 mist=haze+dayLight*g*.18;
 if(uBasement>.5){f=1.-exp(-.026*d);mist=vec3(.045,.095,.11);}
 return mix(c,mist,f);
}`;
const solidVS=`
#ifdef COMBED
attribute vec4 fiber;
varying vec4 filament;
#endif
#ifdef USE_INSTANCING
 attribute vec4 finish;
#else
 uniform vec3 base;uniform float surfaceID;
#endif
uniform float uTime;
#ifdef MANTLE
uniform vec3 clothWind;
#endif
varying vec3 vP,vN,vC,vSize,vLocal;
varying vec2 vUv;
varying float vK;
void main(){
 vec4 p=vec4(position,1.);vec3 n=normal;
 #ifdef USE_INSTANCING
  vC=instanceColor;vSize=finish.yzw;vK=finish.x;
  mat3 basis=mat3(instanceMatrix);
  n/=max(vec3(.000001),vec3(dot(basis[0],basis[0]),dot(basis[1],basis[1]),dot(basis[2],basis[2])));
  p=instanceMatrix*p;n=basis*n;
 #else
  vC=base;vK=surfaceID;vSize=vec3(1.);
 #endif
 #ifdef MANTLE
  float move=clothWind.x,lift=clothWind.y,i=clothWind.z;
  float w=uv.x-.5,q=uv.y,s=q*q;
  p.x+=s*(.067*sin(uTime*1.83+q*3.7+i*.24)+.037*sin(uTime*2.52+w*4.+q*1.1)-move*.066);
  p.y+=s*(.15*lift+.14*move+.033*sin(uTime*2.4+uv.x*7.));
  p.z+=s*(.051*sin(uTime*2.1+w*5.+q*1.7)+move*(.34+.061*sin(uTime*6.+w*4.))+lift*.17);
  p.z+=q*.022*sin(31.*w+q*5.-uTime*2.2);
  n.x+=.26*sin(31.*w+q*5.-uTime*2.2)*q;
  n.y+=q*(move*.4+lift*.18);
 #endif
 if(abs(vK-30.)<.25){
  float strength=uv.y*uv.y;
  p.xyz+=strength*vec3(.141*sin(uTime*1.127+p.z*.373+uv.y*4.14),.069*cos(6.74*uv.x+uTime*1.531),.157*sin(uTime*1.429+uv.y*5.36+p.x*.313));
 }
 #ifdef COMBED
  filament=vec4(normalize(mat3(modelMatrix)*fiber.xyz),fiber.w);
 #endif
 vLocal=position*vSize;
 vN=normalize(transpose(mat3(viewMatrix))*normalMatrix*n);
 vP=(modelMatrix*p).xyz;vUv=uv;
 if((vK==10.||vK==11.||vK==26.) && vP.y>0.){
  float h=vK==10.?1.:vK==26.?4.:smoothstep(0.,.8,uv.y);
  // Ease grass below the close chase camera without opening holes in the bank.
  if(vK==11.){
   float sway=smoothstep(.68,2.76,length(cameraPosition.xz-vP.xz));
   vP.y-=max(0.,vLocal.y)*(1.-sway)*.973;h*=sway;
  }
  vP.x+=h*(.086*sin(1.6*uTime+vP.x*.6+vP.z*.44)+.033*sin(3.4*uTime+vP.z*2.));
 }
 gl_Position=projectionMatrix*viewMatrix*vec4(vP,1.);
}`;
const shadowGL=`
uniform sampler2D mapSun,mapNear;uniform mat4 sunVP,nearVP;
float penumbra(sampler2D dep,vec3 coord,float bias,float px){
 float a=0.;
 vec2 off=vec2(.37,.91)*px,uv=coord.xy;
 float z=coord.z-bias;
 a+=step(z,texture2D(dep,uv+off).r);
 a+=step(z,texture2D(dep,uv-off).r);
 a+=step(z,texture2D(dep,uv+vec2(off.y,-off.x)).r);
 a+=step(z,texture2D(dep,uv-vec2(off.y,-off.x)).r);
 return (a+step(z,texture2D(dep,uv).r))*.2;
}
float shadowAt(vec3 p,vec3 n,float d,float nl){
 vec3 s=(sunVP*vec4(p+.125*n,1.)).xyz*.5+.5;
 float k=penumbra(mapSun,s,.00019+.00036*(1.-nl),.00025);
 if(d<52.){
  vec3 q=(nearVP*vec4(p+.031*n,1.)).xyz*.5+.5;
  float edge=max(abs(q.x-.5),abs(q.y-.5));
  if(edge<.497)k=mix(k,penumbra(mapNear,q,.000077+.00013*(1.-nl),.00048),1.-smoothstep(.445,.495,edge));
 }
 return k;
}`;
const solidFS=shaderHead+shadowGL+`
#ifdef MANTLE
uniform vec3 clothWind;
#endif
#ifdef FIGURE
uniform vec4 persona;
#endif
#ifdef COMBED
varying vec4 filament;
#endif
uniform highp sampler2DArray surfaceColor,surfaceNormals;
uniform float enclosed;uniform sampler2D roomField;uniform vec4 roomBasis;
uniform sampler2D leafMap,storm,mirrorMap,lanternMap;uniform mat4 reflectVP;
uniform vec4 emitters[10];uniform vec3 radiance[10];uniform float quality;
vec3 tex(float i,vec2 v){return texture(surfaceColor,vec3(v,i)).rgb;}
vec2 bumps(float i,vec2 v){return (texture(surfaceNormals,vec3(v,i)).rg-.5)*vec2(2.,-2.);}
vec2 skyst(vec3 v){return vec2(atan(v.z,v.x)*.15915494+.18,.402-asin(clamp(v.y,-.999,.999))*.251);}
vec3 normalDir(vec3 n,vec2 b){
 vec3 tn=abs(n.y)>.58?vec3(1.,0.,0.):abs(n.x)>abs(n.z)?vec3(0.,0.,1.):vec3(1.,0.,0.);
 vec3 bn=abs(n.y)>.58?vec3(0.,0.,1.):vec3(0.,1.,0.);
 return normalize(n+tn*b.x+bn*b.y);
}
float grey(vec3 v){return dot(v,vec3(.27,.6,.13));}

varying vec3 vP,vN,vC,vSize,vLocal;varying vec2 vUv;varying float vK;
void main(){
 if(uMirror>.5 && vP.y<.128)discard;
 vec3 N=normalize(vN),P=vP,C=vC;
 #ifdef MANTLE
  const int k=23;
 #else
  int k=int(vK+.1);
 #endif
 if(!gl_FrontFacing)N=-N;
 vec3 eye=cameraPosition-P;float d=length(eye);vec3 V=eye/d;
 vec2 uv=P.xz;
 if(abs(N.y)<.58)uv=vec2(abs(N.x)>abs(N.z)?P.z:P.x,P.y);
 vec3 L=sunlight;float shine=.04,spec=28.,light=0.,dirt=1.,alpha=0.;
 float rng=hash(floor(P.xz*1.3));
 float wide=noise(uv*.52),mid=noise(uv*4.),fine=noise(uv*76.);
 float near=1.-smoothstep(16.,80.,d),grain=near*(fine-.5);
 // A one-pixel move must not reselect the mip from the geometry on
 // the other side of a narrow strip. Use its own footprint in metres.
 float trimLod=clamp(log2(1.+.327*d/(.52+.47*quality))-.47+
   .73*(1.-min(1.,abs(dot(V,N)))),.0,8.);
 float wet=0.;vec3 geomN=N;float bloom=0.;float crackline=0.;
 // The driver compiles separate programs for merged moving objects,
 // hair, cloth, individual world meshes and instanced architecture.
 // Do not expand the entire campus material library for each one.
 #if !defined(MANTLE) && !defined(COMBED)
 #if !defined(FIGURE)
 // Cut a short, tapered sight line only when foliage lies between the
 // chase camera and its subject. The canopy ahead stays intact.
 if((k==10||k==8||k==11)&&d<9.1&&uMirror<.5){
  vec3 axis=walker+vec3(0.,1.31,0.)-cameraPosition;
  float l=length(axis);
  if(l<8.71){
   axis/=max(.02,l);
   vec3 delta=P-cameraPosition;
   float along=dot(delta,axis);
   float r=length(delta-axis*along);
   float radius=k==8?.177:.953;
   if(d<radius+.694||along>-.29&&along<l+.22&&r<radius+along*.271)discard;
  }
 }
 #endif
 if(k==0){shine=.13;C*=1.+.17*grain;}
 if(k==1||k==2||k==14||k==16){
  vec2 v=uv*.2114;
  vec3 pavement=tex(0.,v);
  vec3 rock=tex(1.,uv*.287);
  vec3 moss=tex(3.,uv*.181);
  float aged=smoothstep(.38,.79,wide*.3+mid*.13+noise(uv*.15)*.57);
  float fade=smoothstep(.12,.82,noise(uv*.35)*.75+mid*.25);
  vec2 b=bumps(1.,uv*.287);
  #ifndef FIGURE
  if(k==2||k==16){
   float crack=grey(rock);
   float mask=smoothstep(.31,.78,fade);
   float amt=(k==16?.58:1.);
   vec3 tile=mix(vec3(grey(pavement)),pavement,.35);
   vec2 course=uv*vec2(.887,1.39);
   course.x+=mod(floor(course.y+.5),2.)*.5;
   vec2 stepSize=max(fwidth(course),vec2(.003));
   vec2 mortar=abs(fract(course)-.5);
   float groove=min(mortar.x,mortar.y);
   float joint=(1.-smoothstep(.002,.013+stepSize.y*.318,groove))*(1.-smoothstep(.027,.16,stepSize.y));
   float variation=hash(floor(course+.5));
   C*=mix(tile*1.48,rock*1.75,mask*amt*.61);
   C*=.763+.24*fade+.139*mid+.176*grain+variation*.126;
   C*=1.-joint*.49;
   C+=.041*smoothstep(.007,.009,groove)*(1.-smoothstep(.01,.021,groove))*near;
   C=mix(C,C*moss*1.35,aged*.81*amt);
   b=mix(bumps(0.,v),b,.57*mask);b+=.23*bumps(3.,.181*uv)*aged;
   wet=smoothstep(.35,.64,noise(uv*.33)*.54+noise(uv*.61)*.18+grey(pavement)*.17+mid*.11+.021*b.x);
   wet*=.39+.61*amt;
   wet=max(wet,.32*amt)*(.995-joint*.57);
   C*=1.-.406*wet;b*=(.42-.33*wet)*(1.-.74*smoothstep(6.,48.,d));
   N=normalDir(N,b);
   shine=.16+.72*wet;spec=78.;
  }else
  #endif
  {
   vec2 wall=uv*vec2(.186,.108);
   float rain=tex(1.,wall*vec2(1.75,.51)).r;
   vec3 stains=mix(vec3(grey(rock)),rock,.55);
   C*=mix(vec3(.63),stains*2.41,.68)*(.72+.45*rain+.14*wide+.09*grain);
   float stripe=abs(fract(wall.x*1.79+.33)-.5),seam=abs(fract(wall.y*2.3)-.5);
   if(abs(N.y)<.65)C*=1.-.33*(1.-smoothstep(.002,.007,min(stripe,seam)))*near;
   C=mix(C,C*(vec3(.37,.45,.29)+moss*.89),aged*.8);
   N=normalDir(N,.41*b+.17*bumps(3.,.181*uv));shine=.108;
  }
 }else if(k==3||k==15){
  vec3 ground=tex(2.,uv*.222);
  C=mix(C*vec3(.69,.73,.58),C*.58+vec3(.09,.025,.0),wide)*mix(ground*2.33,vec3(grey(ground)*2.22),.57);
  C*=.67+.32*noise(uv*.138)+.14*grain;
  N=normalDir(N,bumps(2.,uv*.222)*.61);shine=.083;
 }else if(k==4||k==46){
  vec3 worn=textureLod(surfaceColor,vec3(uv*vec2(.37,.195),5.),trimLod).rgb;
  C*=mix(vec3(.58+.73*grey(worn)),worn*1.27,smoothstep(.32,.75,wide)*.47);
  N=normalDir(N,(textureLod(surfaceNormals,vec3(uv*vec2(.37,.195),5.),trimLod).rg-.5)*vec2(.86,-.86));shine=.62;spec=69.;
 }else if(k==5||k==6){
  vec3 R=reflect(-V,N);
  float dx=abs(N.z)>.68?P.x:P.z;
  vec2 room=vec2(dx/3.1,P.y/4.17);
  float seed=hash(floor(room));vec2 f=fract(room);
  vec2 pane=abs(fract(room*vec2(2.,1.))-.5);
  float bars=smoothstep(.47,.49,max(pane.x,pane.y));
  vec3 reflection=texture2D(storm,skyst(R)).rgb*vec3(.52,.74,.84)*(.79+.19*noise(R.xy*12.));
  reflection*=mix(1.,.31,uNight);
  float lit=step(.88-uNight*.08,seed)*(.72+.21*noise(vec2(dx*5.,P.y*.16)));
  float blinds=1.-.15*step(.63,fract(P.y*4.))*near;
  C=mix(C*.57+reflection*.31,C*.52+reflection*.88,seed*.67);
  float shadow=smoothstep(.08,.35,abs(f.x-.42))*smoothstep(.42,.5,abs(f.y-.5));
  C=mix(C,vec3(1.,.7+seed*.08,.39)*blinds,lit*(.48+uNight*.19+uDusk*.21));
  float stains=grey(tex(1.,uv*vec2(.19,.041)));
  C*=1.-.64*bars-.15*shadow;
  C*=.76+.56*stains;
  light=.31+.57*lit;shine=.84;spec=170.;
 #ifdef ARCHITECTURE
 }else if(k==25||(k>=35&&k<=38)){
  // Recess the sill, jambs, curtain and back wall on separate planes. The
  // apparent wall depth stays inside each bay as the camera passes it.
  vec3 R=reflect(-V,N);
  vec3 lateral=normalize(vec3(N.z,.00001,-N.x));
  float dx=dot(lateral,P);
  float h=max(.31,vSize.y),span=k==37?2.27:k==38?2.69:1.811;
  vec2 f=vec2(dx/span,vLocal.y/h+.5);
  vec2 cell=vec2(floor(f.x),floor(P.y-vLocal.y+.5))+vec2(floor(dot(P,N)+.5),.0);
  float seed=hash(cell);
  float breakage=hash(cell+.71);
  float odd=hash(cell+.3981);
  vec2 q=fract(f),edge=min(q,1.-q);
  float line=min(.12,max(.001,.00046*d));
  float rim=smoothstep(.01-line,.017+line,edge.x)*smoothstep(.012-line,.024+line,edge.y);
  vec2 uv0=vec2(dx,P.y);
  float angle=clamp(abs(dot(V,N)),.074,1.);
  float mip=clamp(log2(.87+d*.331/angle),.0,8.);
  float lint=textureLod(surfaceColor,vec3(uv0*vec2(.35,.076),1.),mip).r;
  float frost=textureLod(surfaceColor,vec3(uv0*vec2(.31,.113),3.),mip).r;
  float grime=smoothstep(.14,.63,lint*.74+frost*.36+.064*mid);
  float fresnel=pow(1.-angle,2.87);
  vec3 ref=textureLod(storm,skyst(normalize(R+vec3(.041,.045,.022)*(odd-.5))),clamp(mip+1.,2.44,6.5)).rgb;
  ref*=vec3(.566,.759,.861)*(.86-uNight*.53)*(.32+.66*smoothstep(-.13,.235,R.y));
  vec2 dp=-vec2(dot(lateral,V),V.y)/vec2(span,h)/angle;
  vec2 side=mix(q,1.-q,step(vec2(0.),dp))/max(abs(dp),vec2(.0004));
  float depth=min(min(side.x,side.y),1.421);
  vec2 wall=clamp(q+depth*dp,.0,1.);
  vec2 g=clamp(q+min(.181,depth)*dp,.0,1.);
  vec2 veil=clamp(q+min(.37,depth)*dp,.0,1.);
  float lit=step((k==35?.677:k==36?.744:k==37?.825:.779)-uNight*.121,seed);
  float glaze=1.-smoothstep(39.,176.,d);
  float lumen=lit*(.332+.601*odd+.114*breakage);
  vec3 heat=mix(vec3(.91,.351,.127),vec3(.974,.636,.318),odd);
  if(k==37||k==38)heat=mix(heat,vec3(.473,.833,.909),.716*step(.64,breakage));
  else if(k==35&&breakage>.89)heat=mix(heat,normalize(C),.66);
  float ceiling=smoothstep(.915,.986,wall.y);
  float panel=1.-smoothstep(1.4,1.421,depth);
  float rafters=1.-smoothstep(.021,.055,abs(fract(1.58*depth)-.5));
  float interior=(.23+.62*wall.y+.19*ceiling-.31*panel+.087*grime);
  interior-=.069*rafters*panel;
  vec2 spot=vec2(wall.x-.344-.31*breakage,wall.y-.762);
  float beam=exp(-dot(spot,spot)*6.17);
  float lamp=(1.-smoothstep(.016,.043+line,abs(spot.y)))*(1.-smoothstep(.131,.256,abs(spot.x)));
  vec3 room=vec3(.048,.068,.073)*(.678+.58*interior);
  room+=lumen*heat*max(.0,(.71*interior+.428*beam+.728*lamp));
  float book=hash(vec2(floor(9.3*wall.x+odd),seed));
  float mullion=1.-smoothstep(.014,.034+line,abs(wall.x-.74));
  float clutter=step(.43,breakage)*step(wall.y,.1+.126*book+.091*odd);
  room*=1.-(.719*clutter+.472*mullion)*glaze;
  float draw=.036+.324*breakage+.124*sin(odd*39.);
  float curtain=1.-smoothstep(draw-.031,draw+.041,min(veil.x,1.-veil.x)+.079*(1.-veil.y));
  float folds=.661+.212*cos(63.81*veil.x+sin(veil.y*4.6))+.127*cos(123.8*veil.x+3.11*veil.y);
  float blind=1.-smoothstep(.0,.043,abs(g.y-(.451+.351*odd)));
  float louver=fract((g.y+.034)*16.);
  float slats=(.271+.569*smoothstep(.42,.72,louver))*(1.-smoothstep(23.,77.,d));
  float rolled=step(.63,odd)*smoothstep(.36+.432*odd,.39+.432*odd,g.y);
  room=mix(room,heat*(.079+lumen*.4)*folds,curtain*.731*glaze);
  room*=1.-.296*blind*rolled-.53*rolled*slats;
  room*=.563+.449*smoothstep(.0,.11,min(edge.x,edge.y));
  C=room*(.804+.321*grime)+C*(.216+.221*breakage)+ref*(.318+.379*seed+1.154*fresnel);
  C*=.761+.37*lint;
  float dirt=(1.-smoothstep(.001,.36,min(edge.y,edge.x*1.56)))*(.56+.44*frost);
  C=mix(C,C*vec3(.74,.648,.632)+.061*vec3(.85,.72,.53)*frost,dirt);
  C*=.43+.57*rim;
  if(breakage>.796&&d<84.){
   vec2 r0=(q-vec2(.22+odd*.47,.27+seed*.31))*vec2(span,h);
   float a=atan(r0.y,r0.x),r=length(r0);
   float scar=abs(sin(4.*a+sin(a*15.)*.41+.26*noise(r0*39.)+r*(2.6+odd)))*r;
   float fork=abs(sin(8.*a+sin(a*11.)*.78+r*4.33))*r;
   float crack=(1.-smoothstep(.001,.011+line,min(scar,fork+.003*r)))*(1.-smoothstep(.17,.62+odd*.37,r));
   C=mix(C,vec3(.638,.679,.637),crack*.72*(1.-smoothstep(31.,84.,d)));
   C*=.263+.737*smoothstep(.064,.082,r-(mid-.5)*.14+sin(7.*a)*.023);
  }
  shine=.297+.36*fresnel;spec=82.;light=.674+.17*lit;
 }else if(k==39){
  // Worn edges on the bronze leadwork and the arcades.
  vec2 at=uv*vec2(.42,.191);
  float fade=clamp(log2(.62+d*.352),.3,8.);
  vec3 alloy=textureLod(surfaceColor,vec3(at,5.),fade).rgb;
  vec3 patina=textureLod(surfaceColor,vec3(at*.59,3.),fade).rgb;
  vec3 R=reflect(-V,N);
  float rim=pow(1.-clamp(abs(dot(V,N)),0.,1.),2.);
  vec3 lightBox=textureLod(storm,skyst(R),clamp(1.6+fade*.481,2.,5.)).rgb;
  float brass=smoothstep(.15,.633,alloy.r+patina.g*.214);
  C=C*(.487+.787*alloy+.254*brass)+vec3(.127,.067,.036)*(rim+.109);
  C=mix(C,C*vec3(.49,.808,.77),smoothstep(.383,.716,patina.g)*.88);
  C+=lightBox*(.11+.164*brass+.27*rim);
  shine=.71;spec=51.;
 }else if(k==40){
  float heat=.735+.19*sin(.831*uTime+P.y*.84+.39*P.x)+.19*noise(P.xy*.93+uTime*.076);
  C*=max(.2,heat)*vec3(1.21,1.084,1.112);
  light=.942;shine=.112;
 #endif
 #if !defined(FIGURE)
 }else if(k==34){
  float folds=fbm(uv*.12+P.y*.097);
  C*=.55+.61*folds+.16*max(0.,N.y);
  shine=.013;
 #endif
 #ifdef ARCHITECTURE
 }else if(k==33||k==43){
  // The wool and the inlaid silk are evaluated separately. The fine weave
  // drops out as the embroidery becomes smaller than a screen pixel.
  vec2 p=k==33?vLocal.xz/max(vec2(.01),vSize.xz):vUv-.5;
  if(k==33&&vSize.x<vSize.z)p=p.yx;
  vec2 q=p*vec2(k==33?1.52:.732,k==33?1.:1.251);
  float turn=atan(q.y,q.x+.0000001),r=length(q);
  vec2 e=.5-abs(p);
  float hem=min(e.x,e.y);
  float aa=clamp(d*.00088/(.6+abs(dot(N,V))),.0015,.041);
  float band=1.-smoothstep(.002,.006+aa,min(abs(hem-.047),abs(hem-.101)));
  float brocade=(1.-smoothstep(.004,.009+aa,abs(hem-.074-.015*cos(100.*(p.x+p.y)))))*(1.-smoothstep(.009,.03,aa));
  float fillet=min(abs(r-.221),abs(r-.246));
  float petals=abs(r-(.144+.061*cos(turn*8.)));
  float star=min(abs(abs(q.x)+abs(q.y)-.292),abs(abs(q.x)+abs(q.y)-.318));
  float needle=1.-smoothstep(.002,.006+aa,min(star,min(fillet,min(petals,abs(r-.065)))));
  vec2 mesh=abs(fract(vec2(q.x+q.y,q.x-q.y)*6.338)-.5);
  float tuft=1.-smoothstep(.014,.06+aa*7.,min(mesh.x,mesh.y));
  vec2 st=uv*.93;
  float thread=textureLod(surfaceColor,vec3(st,6.),trimLod).r;
  float stitch=max(band,max(brocade,needle))*(.277+.723*(1.-smoothstep(.008,.048,aa)));
  C*=mix(.78,1.19,step(.084,hem))*(1.-.273*tuft);
  C=mix(C,vec3(.93,.688,.382)*(.876+.114*cos(turn*7.)),stitch*.811);
  C*=.513+thread*.773+.27*mid+.163*grain;
  N=normalDir(N,(textureLod(surfaceNormals,vec3(st,6.),trimLod).rg-.5)*.86);
  shine=.061+.131*stitch;spec=28.;
 }else if(k==44){
  // A dead spectrometer still traces the pulse from the centre of the lake.
  vec2 u=vUv,q=(u-.5)*vec2(1.782,1.);
  float aa=clamp(.00164*d,.002,.036);
  float seed=hash(floor(P.xz*.177));
  vec3 beam=mix(vec3(.416,1.,.882),vec3(.997,.592,.261),step(.414,C.r));
  vec2 grid=abs(fract(q*12.)-.5);
  float paper=1.-smoothstep(.007,.039+aa*9.,min(grid.x,grid.y));
  vec2 axis=q+vec2(.368,.0);float r=length(axis);
  float a=atan(axis.y,axis.x+.000001);
  float arc=min(abs(r-.32),min(abs(r-.276),abs(r-.145)));
  float plot=1.-smoothstep(.001,.003+aa,min(arc,abs(r-.194-.054*sin(5.*a+seed*4.743))));
  float tick=(1.-smoothstep(.022,.067+aa*12.,abs(sin(a*24.))))*(1.-smoothstep(.012,.026,abs(r-.299)));
  float pulse=.37*exp(-abs(q.x-.481)*11.)*sin(q.x*72.+uTime*1.04+seed*4.);
  float wave=abs(q.y-.05-.045*cos(q.x*31.+seed*13.)-pulse);
  float signal=(1.-smoothstep(.003,.008+aa,wave))*step(.017,q.x)*step(q.x,.789);
  signal+=step(.001,q.x)*step(q.x,.756)*step(.186,abs(q.y))*step(.031,fract(q.x*19.))*step(.257,fract(q.y*36.))*step(abs(q.y),.315+.079*sin(31.*q.x));
  float edge=min(.5-abs(q.y),.892-abs(q.x));
  float border=1.-smoothstep(.002,.007+aa,abs(edge-.043));
  vec3 panel=vec3(.013,.035,.046)+beam*(.037+.051*paper+.388*border+plot*.731+tick*.393+.568*signal);
  C=panel*(.72+.22*mid+.064*grain)*smoothstep(.006,.034,edge);
  C+=vec3(.035,.061,.053)*(1.-smoothstep(.11,.64,r));
  light=.913;shine=.31;spec=62.;
 }else if(k==45){
  float spark=.965+.251*noise(P.xz*7.71+vec2(uTime*6.8,uTime*2.136));
  C*=spark*vec3(1.36,1.05,.817);light=1.;
 }else if(k==29||k==30||k==32){
  vec2 f=vUv;
  vec2 uvo=uv*vec2(.37,.26);
  float fleck=grey(textureLod(surfaceColor,vec3(uvo,5.),trimLod).rgb);
  float mottled=grey(textureLod(surfaceColor,vec3(uvo*.72,3.),max(0.,trimLod-.461)).rgb);
  vec3 R=reflect(-V,N);
  float facing=pow(1.-min(1.,abs(dot(V,N))),2.4);
  if(k==29){
   vec3 patina=textureLod(surfaceColor,vec3(uvo*vec2(.76,.55),5.),max(0.,trimLod-.448)).rgb;
   float rust=smoothstep(.26,.724,(1.-wide)*.481+patina.r*.486+mottled*.318);
   float bright=1.-smoothstep(.016,.091,min(abs(f.x-.264),abs(f.x-.721)));
   vec3 env=textureLod(storm,skyst(R),clamp(2.71+trimLod*.51,2.71,6.346)).rgb;
   C*=.491+fleck*.786+mottled*.334;
   C=mix(C,C*vec3(.67,.923,.991),rust*.721);
   C+=vec3(.339,.258,.152)*(bright*.373+facing*.316)*(.24+.81*fleck);
   C+=env*(.214+.581*facing)*(.29+.76*fleck);
   shine=.78-.41*rust;spec=63.;
   N=normalDir(N,(textureLod(surfaceNormals,vec3(uvo,5.),trimLod).rg-.5)*vec2(.58,-.58));
  }else if(k==30){
   float linen=tex(6.,uv*1.04).r;
   float tear=grey(tex(1.,uv*vec2(.71,.31)));
   float dist=abs(f.x-.5);
   float fringe=smoothstep(.46,.49,dist);
   float hem=abs(dist-.418);
   vec2 q=f-vec2(.5,.303);
   q.y*=2.;
   float a=atan(q.y,q.x),rad=length(q);
   float emblem=min(abs(rad-.193),abs(rad-.224));
   emblem=min(emblem,abs(sin(a*4.+.241))*rad+.5*max(0.,rad-.283));
   float leaf=1.-smoothstep(.002,.012,min(emblem,min(hem,abs(hem-.023))));
   float hole=smoothstep(.12,.28,tear);
   if(tear<.135&&f.y>.51&&near>.61)discard;
   C*=.52+linen*.93+grain*.193;
   C=mix(C,vec3(.915,.692,.383),leaf*hole*.81+fringe*.21);
   C*=.62+.489*hole;
   N=normalDir(N,bumps(6.,uv)*.66);
   shine=.214;spec=19.;
  }else{
   vec3 ref=texture2D(storm,skyst(R)).rgb;
   float cut=abs(f.x-.5),v=abs(fract(f.x*9.+f.y*.271+wide*.129)-.5);
   float vein=1.-smoothstep(.008,.064,v);
   float stria=tex(1.,vec2(f.x*3.1+uv.x*.073,f.y*.521)).r;
   C=C*(.083+stria*.618+ref*.427+vein*.166+facing*.583)*(.73+abs(N.x)*.298+.124*wide);
   C+=vec3(.228,.312,.352)*pow(max(0.,1.-f.y),7.);
   C+=vec3(.361,.473,.49)*smoothstep(.426,.49,cut)*.37;
   light=.474+.174*vein;shine=.931;spec=72.;
  }
 }else if(k==26){
  vec4 leaf=texture2D(leafMap,vUv);
  if(leaf.a<.416)discard;
  N=normalize(N*.54+vec3(0.,.84,.14));
  float veins=fbm(P.xz*.42+vec2(P.y*.16,uTime*.11));
  float amber=smoothstep(.21,.83,veins*.73+leaf.r*.27);
  C*=vec3(1.18,1.07,.84)*(.38+leaf.r*.63+amber*.51);
  C+=vec3(.54,.26,.064)*pow(amber,2.);light=.55+.218*amber;
  shine=.417;spec=24.;
 #endif
 #if !defined(FIGURE)
 }else if(k==28){
  float glow=fbm(uv*vec2(1.14,.26)+.041*uTime);
  C*=vec3(1.31,.948,.61)*(.51+glow*1.34)*(.72+.57*fine);
  light=.38+glow*.61;
 }else if(k==27||k==41){
  // Cylindrical bark follows even the roots that grow backwards along the ceiling.
  // Periodic perturbations preserve both the color and the normal at the seam.
  float stem=k==27?1.:0.;
  vec2 q=vUv;
  q.x+=.048*sin(2.63*q.y+q.x*6.283185)+.092*sin(q.y*1.014+q.x*12.56637);
  vec2 st=vec2(q.x,q.y*.336);
  float lod=clamp(log2(max(.5,d*.521)),.25,7.);
  vec3 bark=textureLod(surfaceColor,vec3(st,4.),lod).rgb;
  vec2 ridges=(textureLod(surfaceNormals,vec3(st,4.),lod).rg-.5)*vec2(2.,-2.);
  vec3 fibres=textureLod(surfaceColor,vec3(st*vec2(2.,.27),1.),min(8.,lod+.37)).rgb;
  float ph=6.283185*(q.x*6.+.081*sin(q.y*2.4));
  float rough=sin(ph)*.48+cos(ph*2.+.81)*.212+.311*grey(bark);
  float flutes=smoothstep(-.54,.481,rough);
  float soften=1.-smoothstep(23.,87.,d);
  float moss=smoothstep(.355,.743,grey(fibres)+.28*wide);
  vec3 pigment=C;
  C*=.331+1.782*bark+.604*fibres;
  C*=.67+.286*flutes*soften+.392*moss+.186*wide;
  C=mix(C,C*vec3(.611,.803,.665),.45*moss*max(.0,N.y));
  float ochre=smoothstep(.44,.707,grey(fibres)+grey(bark)*.43);
  float fissure=1.-smoothstep(.031,.112,abs(fract(q.x*3.+.12*sin(.89*q.y))-.473));
  float gap=ochre*fissure*soften;
  C+=pigment*(.057+.116*max(.0,N.y));
  C+=vec3(.923,.477,.076)*gap*(.142+.992*stem);
  light=gap*(.17+.576*stem);
  if(k==27){
   // Sap wicks through splits in the old bark, branching in local wood space.
   float cloud=textureLod(grainMap,(st*vec2(11.2,3.17)+.46)/512.,0.).r;
   float sparks=textureLod(grainMap,(st*vec2(72.,20.1)+.079)/512.,clamp(log2(.058*d+1.),0.,6.)).r;
   float flawsTree=grey(fibres);
   float channels=sin(6.283185*(q.x+.271*cloud+.397*flawsTree+.173*fibres.r));
   float pulses=.711+.211*sin(st.y*1.61-uTime*.511+q.x*5.712)+.052*sin(.41*uTime+P.y*2.37);
   float split=1.-smoothstep(.003,.127,abs(channels));
   float sooty=smoothstep(.172,.826,.53*cloud+.36*sparks+.48*flawsTree);
   float vein=smoothstep(.64,.858,.371*cloud+flawsTree*.694+.261*sparks);
   float hot=(.639*split*sooty+.671*vein+.107*sooty)*pulses;
   C+=vec3(1.02,.553,.075)*hot;
   light+=hot*.83+.122*sooty;
  }
  N=normalDir(N,ridges*1.489+vec2(.173*cos(ph),.021)*soften);
  shine=.253+.077*moss;spec=23.;
 #endif
 #ifdef ARCHITECTURE
 }else if(k==42){
  // Reflected cold sky, deep translucent body, a cloudy base and weathered edges.
  vec3 R=reflect(-V,N);
  vec2 coord=vUv,at=vec2(P.x+P.z*.651,P.y-.255*P.x);
  float lod=clamp(log2(max(1.,d*.765)),.11,7.);
  vec3 ref=textureLod(storm,skyst(R),clamp(2.24+log2(1.+d*.084),2.24,6.1)).rgb;
  float flaws=grey(textureLod(surfaceColor,vec3(at*vec2(1.39,.393),1.),lod).rgb);
  float striae=textureLod(grainMap,(at*vec2(64.,4.)+.5)/512.,clamp(log2(.14*d+.63),0.,8.)).r;
  float fracture=abs(fract(coord.y*(3.17+2.*N.z)+coord.x*.347+.49*flaws)-.173);
  float vein=(1.-smoothstep(.004,.029,fracture))*(1.-smoothstep(16.,39.,d));
  float r=pow(max(0.,1.-abs(dot(N,V))),2.2);
  float edge=1.-smoothstep(.004,.048,min(coord.x,1.-coord.x));
  float apex=smoothstep(.69,.962,coord.y);
  float s=smoothstep(.053,.774,coord.y+.19*striae+.147*flaws);
  vec3 tint=C;
  C*=mix(vec3(.086,.061,.092),vec3(.654,.746,.882),s)*(.297+.45*flaws+.426*striae+.732*abs(N.x));
  C+=ref*(.132+.206*r+.234*apex)*(.217+1.031*s);
  C+=mix(tint,vec3(.81,.935,1.),.381)*(.183*vein+.481*edge+.247*apex+.351*r);
  C+=tint*.46*smoothstep(.48,.723,flaws+.259*striae)*s;
  shine=.97;spec=61.;light=.183+.379*s+.199*apex;
 #endif
 }else if(k==7){
  vec2 st=abs(N.y)>.66?uv.yx:uv;
  float warp=noise(st*vec2(8.1,1.17));
  st.x+=.032*warp+.016*sin(st.y*3.27+warp*.875);
  vec2 p=st*vec2(.31,.107);
  float oak=grey(textureLod(surfaceColor,vec3(p,4.),trimLod).rgb);
  float knot=.5+.5*sin(255.*st.x+warp*6.28+oak*19.7);
  float fibres=noise(st*vec2(169.,6.623));
  float varnish=smoothstep(.19,.83,warp+.16*oak-.115*wide);
  float atten=1.-smoothstep(2.,12.,d);
  C*=(.642+.373*oak+.207*warp+.164*varnish+.189*mid+.17*grain+((knot-.5)*.16+(fibres-.5)*.24)*atten);
  vec2 b=textureLod(surfaceNormals,vec3(p,4.),trimLod).rg-.5;
  N=normalDir(N,b*.411+vec2(.181*(fibres-.5),.034*(knot-.5))*atten);
  shine=.068+.224*varnish;spec=42.;
 }else if(k==8){
  vec2 p=uv*vec2(.64,.245);
  vec3 bark=tex(4.,p);
  C*=vec3(grey(bark)*2.8)*.57+bark*1.67;
  C*=.79+.26*wide;N=normalDir(N,bumps(4.,p)*1.53);
  shine=.18;
 }else if(k==9){light=1.;
 #ifdef ARCHITECTURE
 }else if(k==10||k==11){
  if(k==10){
   vec4 leaf=texture2D(leafMap,vUv);
   if(leaf.a<.375||d<.386)discard;
   N=normalize(vec3(0.,.81,.24)+N*.77);
   C*=.39+leaf.r*.78+.136*mid;
  }
  if(k==11){
   if(d<.496)discard;
   C*=.417+.66*vUv.y;
   C=mix(C,C*vec3(1.387,1.185,.973),smoothstep(.7,.923,vUv.y));
  }
  C*=.64+.28*wide+.19*mid;shine=.084;
 #endif
 }else if(k==12){
  vec3 R=reflect(-V,N);
  // Across thin adjacent facets, derivatives sample unrelated normals.
  // Use a roughness floor and distance LOD independent of 2x2 pixel grouping.
  vec3 ref=textureLod(storm,skyst(R),clamp(2.86+log2(1.+d*.095),2.86,6.2)).rgb;
  float stria=grey(textureLod(surfaceColor,vec3(uv*vec2(.26,.043),1.),clamp(log2(.68*d+1.24),.3,8.)).rgb);
  C*=.2+.22*abs(N.x)+.43*ref+.57*stria;
  float rim=pow(1.-abs(dot(N,V)),3.);
  C+=rim*vec3(.22,.28,.31)+.09*max(.0,sin(.62*P.y+N.z));
  float scuff=textureLod(grainMap,(uv*47.+.5)/512.,clamp(log2(1.+.483*d),0.,8.)).r-.5;
  float clouds=textureLod(grainMap,(uv*.52+.5)/512.,max(0.,log2(.0032*d+.64))).r;
  C*=.91+.17*clouds+.044*scuff*near;
  shine=1.4;spec=43.;light=.56;
 }else if(k==13){
  vec2 f=uv*.98;
  float l=tex(6.,f).r;
  C*=.47+l*1.34+.18*grain;shine=.19;
  N=normalDir(N,bumps(6.,f)*.57);
 }
#endif
#if defined(FIGURE) || defined(MANTLE)
 vec3 woven=vLocal;
 vec2 t=vec2(woven.x+woven.z*.73,woven.y-woven.z*.42);
 #ifdef MANTLE
 t=vUv*vec2(.47,1.09);
 #endif
 vec3 worn=tex(5.,t*2.51);float grainA=noise(t*447.);
 float bevel=pow(1.-abs(dot(N,V)),2.7);
 vec3 albedo=C;
 if(k==17){
  vec3 patina=mix(tex(5.,t*vec2(3.67,2.9)),tex(5.,woven.zy*vec2(4.319,4.09)+woven.x*.58),.329);
  float flank=smoothstep(.24,.69,grey(patina));
  float bronze=clamp((C.r-C.b)*3.,0.,1.);
  C*=mix(vec3(.57)+.75*patina,vec3(.75+.53*grey(worn)),.43);
  float cuts=grey(tex(1.,woven.zy*vec2(5.27,3.682)+woven.x*.65));
  float fleck=smoothstep(.53,.69,cuts+grainA*.138);
  float pits=smoothstep(.07,.27,cuts+.08*grainA);
  C*=.89+.167*flank+.171*fleck-.34*(1.-pits);
  C+=.052*pow(grainA,4.);
  N=normalDir(N,bumps(5.,t*2.49)*.185+bumps(1.,t*1.64)*.132);
  shine=.93+.17*flank;spec=74.-29.*flank;
 #ifndef COMBED
 }else if(k==18){
  vec3 s=tex(4.,t*2.51);
  C*=.58+1.1*grey(s)+.21*grainA;
  N=normalDir(N,bumps(4.,t*2.11)*.149);shine=.28;spec=51.;
 }else if(k==19){
  vec2 q=t*vec2(54.,58.);q.x+=.5*mod(floor(q.y),2.);
  vec2 o=fract(q)-.5;float holes=1.-smoothstep(.055,.139,abs(length(o)-.331));
  C*=.34+.7*holes;N=normalDir(N,holes*.71*o);shine=.57*holes;spec=29.;
 }else if(k==20||k==23){
  vec2 q=vec2(t.x+t.y,t.x-t.y)*13.;
  float seam=1.-smoothstep(.006,.046,min(abs(fract(q.x)-.5),abs(fract(q.y)-.5)));
  float thread=grey(tex(6.,t*3.1)),stain=grey(tex(1.,t*1.71));
  float fabricNap=grey(tex(6.,woven.zy*4.683+woven.x*2.46));
  C*=.441+thread*.708+stain*.477+.169*grainA+.32*fabricNap;
  N=normalDir(N,bumps(6.,t*2.1)*.28);shine=.047;
  if(k==20)C*=1.-.169*seam;
  #ifdef MANTLE
   vec2 cloth=vUv;
   float fringe=smoothstep(.6,1.04,cloth.y)+smoothstep(.36,.55,abs(cloth.x-.5));
   float weather=fbm((t+clothWind.z)*27.)+.197*grainA;
   if(fringe*weather>.591)discard;
   C=mix(C,C*vec3(.84,.78,.70)+vec3(.105,.087,.063),clamp(fringe*weather,0.,1.));
   if(clothWind.z>1.5){
    float u=abs(cloth.x-.53);
    float b=abs(fract(cloth.y*3.56+u*1.67-u*u*.77)-.47);
    float b2=abs(fract(cloth.y*3.56-u*1.81+u*u*.79)-.5);
    float leaf=max((1.-smoothstep(.002,.014,b))*(1.-smoothstep(.26,.38,u)),(1.-smoothstep(.0,.014,b2))*(1.-smoothstep(.018,.064,b-.012)));
    leaf=max(leaf,1.-smoothstep(.0,.008,u));
    leaf=max(leaf,1.-smoothstep(.0,.006,abs(u-.399)));
    C=mix(C,vec3(.74,.55,.35)*(.62+grainA*.36),leaf*smoothstep(.26,.56,weather)*(1.-smoothstep(.76,.98,cloth.y)));
   }
  #endif
 #endif
 }else if(k==21){
  C*=.71+.27*grainA;shine=.165;spec=58.;
   #ifdef FIGURE
   float silver=persona.y*(.072+.544*smoothstep(.45,.81,noise(vLocal.xy*vec2(649.,11.))));
   C=mix(C,vec3(.461,.449,.413),silver);
   #endif
 }else if(k==22){
  vec3 q=vLocal;
  float bag=exp(-pow(abs(abs(q.x)-.034)*56.,2.)-pow(abs(q.y+.009)*95.,2.));
  float beard=(1.-smoothstep(-.105,-.06,q.y))*.21;
  C*=1.-bag*.31-beard*(1.+grainA*.73);
  C*=.956+grainA*.086;C.r+=.026;
  shine=.135;spec=29.;
 }else if(k==24){shine=.62;spec=159.;}
#endif
 float nl=max(0.,dot(N,L));float ao=1.;
 float shadow=1.;
 if(uBasement<.5&&nl>.001&&k!=9)shadow=shadowAt(P,N,d,nl);
 vec3 amb=mix(vec3(.45,.405,.39),vec3(.77,.83,.94),clamp(N.y*.42+.47,0.,1.));
 amb=mix(amb,amb*vec3(.56,.665,.75),uDusk);
 amb=mix(amb,vec3(.2,.28,.45)+.085*N.y,uNight);
 float direct=nl*shadow;
 vec3 sun=dayLight*(.77+.026*uDusk);
 float specular=shine*pow(max(0.,dot(N,normalize(V+L))),spec)*shadow;
 if(k==10||k==11)amb+=.13*dayLight*max(.0,dot(-V,L));
 vec3 c=C*(amb+direct*sun)+specular*dayLight;
 if(k==4||k==12||k==13)c+=pow(1.-abs(dot(N,V)),3.)*dayLight*.19;
 if(uBasement>.5){
  c=C*vec3(.36,.54,.58)*(.72+.33*max(0.,N.y));
  c+=vec3(.13,.29,.32)*C*pow(max(0.,cos(P.z*.46+P.x*.46)),4.);
 }
 if(k!=9&&k!=10&&k!=11){
  vec3 d0=P-walker;d0.y-=1.4;
  c+=vec3(1.,.69,.40)*C*(.25+uNight*.72+uBasement*.98)*max(.18,dot(N,-normalize(d0)))/(1.+dot(d0,d0)*.135);
 }
 #if !defined(FIGURE) && !defined(MANTLE)
 if(k!=9&&uBasement<.5&&P.y>-.41&&P.y<11.21&&d<218.){
  vec3 bounce=textureLod(lanternMap,P.xz/1280.+.5,clamp(log2(.0038*d+.684),0.,2.)).rgb;
  float rise=1.-smoothstep(2.8,11.21,P.y);
  float amount=(.271+.519*uDusk+.723*uNight)*rise*(1.-smoothstep(124.,218.,d));
  amount*=.841+.087*textureLod(grainMap,(P.xz*.56+.5)/512.,.0).r+.073*textureLod(grainMap,(P.xz*3.711+.5)/512.,.0).r;
  amount*=1.-.738*enclosed;
  bounce*=mix(vec3(1.),bounce,.427);
  // Only diffuse reflectance receives this indirect light. Polished
  // mouldings already reflect both the environment and the nearest lamps.
  bool polished=k==4||k==29||k==39||k==46;
  vec3 diffuse=polished?mix(vC,C,.169)*.583:C;
  c+=bounce*(diffuse*.886+vec3(.117+.086*wet+.081*max(0.,N.y)))*amount;
 }
 #endif
 if(k!=9&&d<54.){
  for(int i=0;i<10;i++){
   vec3 vecL=emitters[i].xyz-P;
   float r2=dot(vecL,vecL)+.04;float rad=emitters[i].w;
   float a=max(0.,1.-r2/(rad*rad+.01));
   if(a<.001)continue;
   vec3 l=normalize(vecL);float lambert=max(.08,dot(N,l));
   float specular=pow(max(0.,dot(N,normalize(V+l))),spec*.78)*shine;
   c+=radiance[i]*(C*lambert+vec3(specular))*(3.4*a*a/(r2+.85));
  }
 }
 #if !defined(FIGURE) && !defined(MANTLE)
 float above=P.y-roomBasis.w;
 if(roomBasis.z>.0&&above>-.014&&above<3.33&&d<112.&&uMirror<.5&&k!=9&&k!=44&&k!=45){
  vec2 plan=(P.xz-roomBasis.xy)*roomBasis.z+.5;
  float nearPlane=(1.-smoothstep(.0,.57,above))*(1.-smoothstep(76.,112.,d));
  vec4 field=textureLod(roomField,plan,clamp(.127+.036*d,.17,2.8));
  float broad=textureLod(roomField,plan,2.317).r;
  vec3 lamp=field.gba*field.gba;
  c+=lamp*(C*.661+vec3(.124,.113,.096))*(1.-smoothstep(1.61,3.33,above))*.97;
  float atrium=(.353*field.r+.283*broad)*nearPlane;
  c*=1.-atrium*(.572+.428*max(.0,geomN.y));
 }
 #endif
 if(wet>.02&&geomN.y>.8&&uBasement<.5&&enclosed<.5&&quality>.5&&d<105.&&uMirror<.5){
  vec4 p0=reflectVP*vec4(P,1.);
  vec2 puv=p0.xy/p0.w*.5+.5;
  float fade=smoothstep(0.,.18,min(min(puv.x,1.-puv.x),min(puv.y,1.-puv.y)));
  vec3 refl=texture2D(mirrorMap,clamp(puv+(N.xz-geomN.xz)*.087,.002,.998)).rgb;
  float fr=(.096+.411*pow(max(0.,1.-abs(dot(N,V))),2.4))*smoothstep(.01,.06,p0.w);
  fr*=1.-smoothstep(.087,.59,abs(P.y));
  c=mix(c,refl,wet*fr*fade*(1.-smoothstep(43.,87.,d)));
 }
 #if defined(FIGURE) || defined(MANTLE)
 if(k>=17||k==4||k==13||k==12){
  vec3 R=reflect(-V,N);
  float keyA=max(0.,dot(N,normalize(vec3(-.56,.71,.48))));
  float keyB=max(0.,dot(N,normalize(vec3(.51,.63,-.72))));
  float stripA=exp(-abs(R.y-.36-R.x*.36)*12.1);
  float stripB=exp(-abs(R.y+.63+R.x*.21)*16.);
  vec3 studio=texture2D(storm,skyst(R)).rgb;
  if(k==17||k==4||k==19){
   float gold=clamp((albedo.r-albedo.b)*3.6,0.,1.);
   vec3 tint=mix(vec3(.94,.96,1.),vec3(1.,.73,.4),gold);
   vec3 specLight=(studio*.22+vec3(.57,.75,.94)*stripA*.54+vec3(.87,.62,.41)*stripB*.31);
   c=c*.68+C*(.12+.16*keyA)+tint*specLight*(.27+.31*gold+.45*bevel);
   c+=tint*(.15+.18*keyA)*bevel;
  }else if(k==22||k==24){
   c=C*(vec3(.46,.40,.37)+.24*keyA+.24*keyB+.24*max(0.,dot(N,V)))+.12*bevel;
   c+=direct*dayLight*C*.42+specular*.19;
  }else if(k==21){
   #ifdef COMBED
   // Each lock has its own longitudinal direction. The lobe follows this
   // tangent as the player turns, with a second, slightly warmer rim.
   vec3 axis=normalize(filament.xyz);
   vec3 axisEye=normalize(mat3(viewMatrix)*axis);
   vec3 viewEye=normalize(mat3(viewMatrix)*V);
   vec3 H=normalize(viewEye+normalize(vec3(-.66,.79,.37)));
   float primary=dot(axisEye,H);
   float secondary=dot(axisEye,normalize(viewEye+vec3(.79,.84,-.573)));
   float lobe=exp(-37.*(primary-.09)*(primary-.09));
   float fill=exp(-21.*(secondary+.15)*(secondary+.15));
   float sca=1.-smoothstep(.96,3.1,d);
   float variation=textureLod(grainMap,vec2(filament.a*43.,woven.y*37.)/512.,clamp(log2(d*2.+.428),.0,5.)).r;
   float streak=1.+sca*.663*(variation-.54);
   vec3 nw=mat3(viewMatrix)*N;
   float facing=.31+.69*max(.0,nw.z);
   float topLight=smoothstep(-.013,.101,woven.y);
   float occl=.797+.17*topLight+.193*smoothstep(.063,.106,length(woven.xz));
   c=C*vec3(.791,.768,.722)*(.933+.182*keyA)*occl*streak;
   c+=vec3(.192,.206,.231)*(lobe*.689+stripA*.279)*streak*facing;
   c+=vec3(.137,.111,.106)*(.782*fill+.166*stripB)*streak*facing;
   c+=vec3(.065,.071,.087)*pow(bevel,1.42)*(.35+keyA*.71)*(.34+.73*topLight);
   #else
   c=C*(.751+.258*keyA)+specular*.363;
   #endif
  }else if(k==23||k==20||k==18||k==13){
   c=mix(c,C*(.60+.29*keyA+.19*keyB),.54)+vec3(.14,.13,.15)*bevel*.49;
  }else if(k==12){
   vec3 direction=normalize(N+V*.44);
   vec2 crystalUv=vec2(woven.x*.76+woven.z,woven.y-.177*woven.x+.16*woven.z);
   float layer=fbm(crystalUv*vec2(283.,141.));
   float glimmer=smoothstep(.46,.77,layer);
   float split=1.-smoothstep(.014,.11,abs(fract(crystalUv.y*38.+crystalUv.x*33.+layer*.428)-.53));
   vec3 geode=textureLod(storm,skyst(refract(-V,N,.61)),2.8).rgb;
   vec3 core=mix(c*vec3(.591,.542,.686),geode*vec3(.419,.439,.72),.271);
   c=mix(core,c,.08+.466*glimmer)+vec3(.396,.331,.51)*stripA*.894+.271*bevel;
   c+=vec3(.613,.522,.546)*(.222*split*layer+.258*smoothstep(.789,.917,layer))+.331*keyB*studio;
  }
  c*=1.-.16*uNight;
 }
 #endif
 #if !defined(FIGURE) && !defined(MANTLE)
 if(k==34){
  float slope=smoothstep(-.01,.22,normalize(P-cameraPosition).y);
  float low=1.-smoothstep(4.,181.,P.y);
  vec3 smoke=mix(haze*.792,haze,low)+dayLight*.056;
  float mist=fbm(P.xz*.019+vec2(-.01,.014)*uTime+P.y*.027);
  c=mix(c,smoke,.13+mist*low*.63);
  c*=.7+.11*slope;
 }
 if(k==26)c+=.11*vec3(1.,.52,.17);
 #endif
 c=mix(c,C,light);

 if(P.y>-.1&&P.y<.4&&abs(N.y)<.65)c*=.82+.18*smoothstep(0.,.4,P.y);
 gl_FragColor=vec4(fogged(c,P,d),1.);
}`;
const skyVS=`
varying vec3 dir;
void main(){dir=position;vec4 p=projectionMatrix*vec4(mat3(viewMatrix)*position,1.);gl_Position=p.xyww;}`;
const skyFS=shaderHead+`
varying vec3 dir;
uniform sampler2D storm;
void main(){
 vec3 v=normalize(dir);float up=max(.0,v.y),s=clamp(dot(sunlight,v),0.,1.);
 vec2 uv=vec2(atan(v.z,v.x)*.15915494+.18+uTime*.00038,.391-asin(clamp(v.y,-.999,.999))*.239);
 vec3 photo=texture2D(storm,uv).rgb;
 float b=dot(photo,vec3(.25,.64,.11));b=.76*b+.24*fbm(v.xz*9.641+uTime*.0072);
 vec3 c=mix(skyHigh,skyLow,smoothstep(.29,.86,b));
 c*=.49+.58*smoothstep(.2,.9,b);c*=1.-.39*uDusk;
 c+=dayLight*pow(s,9.)*.109*(.36+b);
 float ad=length(v-sunlight);
 c+=dayLight*(.12*pow(s,42.)+.21*pow(s,250.))*.78;
 if(uDusk>.5){
  vec3 X=normalize(cross(sunlight,vec3(0.,1.,0.)));
  vec2 st=vec2(dot(v,X),dot(v,cross(X,sunlight)));
  float r=.0573;
  float a=atan(st.y,st.x);
  vec2 arc=vec2(cos(a),sin(a));
  float plume=fbm(arc*6.7+uTime*.051+ad*36.);
  float turbulence=fbm(arc*57.+ad*114.+vec2(0.,uTime*.256));
  float flare=pow(max(0.,plume*1.41+turbulence*.46-.17),3.);
  float tide=.37+.63*fbm(v.xy*52.+uTime*.0047);
  float corona=exp(-abs(ad-r)*mix(29.,196.,1.-plume));
  c+=vec3(.94,.365,.121)*flare*exp(-abs(ad-r)*21.);
  c+=vec3(1.11,.53,.13)*corona*(flare+.48);
  float x=length(st-vec2(-.00061,.00146));
  float ash=fbm(st*66.+vec2(uTime*.055,0.));
  c=mix(c,vec3(.043,.033,.042)+vec3(.068,.041,.036)*ash+.04*pow(x/r,6.),(1.-smoothstep(r-.00051,r+.0004,x))*step(.74,s));
  c+=vec3(1.63,1.015,.406)*(1.32+.42*sin(3.*a))*exp(-abs(x-r)*864.)*tide*step(.74,s);
  c+=vec3(.87,.411,.28)*pow(s,8.)*.118*smoothstep(.24,.79,b);
 }else c+=vec3(.97,.94,.83)*(1.-smoothstep(.037,.039,ad));
 vec2 star=v.xz/(up+.26)*340.;float kt=hash(floor(star));
 c+=step(.996,kt)*(1.-smoothstep(.01,.36,length(fract(star)-.5)))*(.14+uNight*.6)*smoothstep(.12,.63,up);
 c=mix(haze,c,smoothstep(-.019,.311,v.y));
 gl_FragColor=vec4(c,1.);
}`;
const waterVS=`
varying vec3 vP;varying vec4 projected;uniform mat4 reflectVP;
void main(){vP=(modelMatrix*vec4(position,1.)).xyz;projected=reflectVP*vec4(vP,1.);gl_Position=projectionMatrix*viewMatrix*vec4(vP,1.);}`;
const waterFS=shaderHead+shadowGL+`
varying vec3 vP;varying vec4 projected;uniform sampler2D mirrorMap,waterMask;uniform float quality;
void main(){
 if(texture2D(waterMask,(vP.xz+620.5)/1241.).r<.16)discard;
 vec3 view=normalize(cameraPosition-vP);float d=length(vP-cameraPosition);vec2 p=vP.xz;
 vec2 f=vec2(noise(p*vec2(2.8,9.)+vec2(uTime*1.7,0.)),noise(p*vec2(7.,2.2)-vec2(.2,uTime)))-.5;
 f+=.64*(vec2(noise(p*vec2(.7,1.7)+uTime*.39),noise(p*vec2(1.2,3.2)-uTime*.51))-.5);
 float D=distance(p,walker.xz);
 float wake=sin(D*21.-uTime*6.)*exp(-D*1.25)*smoothstep(.16,.6,D)*(1.-smoothstep(-.45,-.15,walker.y));
 f+=normalize(p-walker.xz+vec2(.001,.01))*wake*2.91;
 vec3 n=normalize(vec3(f.x*.136,1.,f.y*.136));
 vec2 uv=projected.xy/projected.w*.5+.5;
 vec3 reflection=texture2D(mirrorMap,clamp(uv+f*.019,vec2(.002),vec2(.998))).rgb;
 if(quality<.5)reflection=mix(haze,skyHigh,view.y);
 float fres=.25+.59*pow(1.-abs(dot(view,n)),3.);
 float s=shadowAt(vP,n,d,.7);
 vec3 bg=mix(vec3(.034,.133,.151),vec3(.082,.34,.345),noise(p*.22))*(.53+.47*s);
 float glitter=pow(max(0.,dot(n,normalize(sunlight+view))),600.)*s;
 vec3 c=mix(bg*(1.-uNight*.68),reflection,fres)+glitter*dayLight*.94;
 c+=vec3(.12,.24,.18)*smoothstep(.71,.82,f.y)*.43;
 gl_FragColor=vec4(fogged(c,vP,d),1.);
}`;
const postVS=`
varying vec2 st;
void main(){st=uv;gl_Position=vec4(position.xy,0.,1.);}`;
const postFS=`
varying vec2 st;
uniform sampler2D frame,depth,glare;
uniform vec2 pixel,solar,clipPlane;
uniform float uTime,quality,uNight,flash,injury,uBasement;
float zAt(vec2 p){float a=texture2D(depth,p).r;return clipPlane.x/(1.-a*clipPlane.y);}
float aoPair(float z,vec2 offset){
 float l=z-zAt(st+offset),r=z-zAt(st-offset);
 float b=.003*z+.017;
 float m=clamp((l+r-b)/(.2+b),0.,1.);
 return m*(1.-smoothstep(.35,2.1,abs(l)+abs(r)));
}
void main(){
 vec3 c=texture2D(frame,st).rgb;
 float z=zAt(st);
 if(quality>.5){
  // Resolve subpixel armour trim against hair, grass and high-contrast panes.
  vec3 a=texture2D(frame,st+pixel*vec2(.52,.52)).rgb;
  vec3 b=texture2D(frame,st+pixel*vec2(-.52,.52)).rgb;
  vec3 d=texture2D(frame,st+pixel*vec2(.52,-.52)).rgb;
  vec3 e=texture2D(frame,st-pixel*vec2(.52,.52)).rgb;
  vec3 l=vec3(.266,.632,.102);
  float aa=dot(a,l),bb=dot(b,l),dd=dot(d,l),ee=dot(e,l);
  vec2 tangent=vec2(aa+bb-dd-ee,-aa-bb+dd+ee);
  tangent.y=bb+ee-aa-dd;
  float contrast=length(tangent);
  tangent=tangent/(contrast+.047);
  vec3 line=.5*(texture2D(frame,st+tangent*pixel*.75).rgb+texture2D(frame,st-tangent*pixel*.75).rgb);
  c=mix(c,line,.411*smoothstep(.081,.414,contrast));
  c+=.126*(c-(a+b+d+e)*.25)*(1.-smoothstep(.141,.384,contrast));
 }
 if(quality>.5&&z<98.){
  float s=clamp(230./z,3.,38.);
  vec2 w=s*pixel;float oc=0.;
  oc+=aoPair(z,vec2(w.x,0.));oc+=aoPair(z,vec2(0.,w.y));
  oc+=aoPair(z,w*.68);oc+=aoPair(z,vec2(w.x,-w.y)*.68);
  oc+=aoPair(z,vec2(.29*w.x,.12*w.y));oc+=aoPair(z,vec2(-.12*w.x,.29*w.y));
  c*=1.-oc*.071*(1.-smoothstep(50.,98.,z));
 }
 vec2 pp=st-.5;
 float v=dot(pp,pp);
 vec3 bloom=texture2D(glare,st).rgb;
 c+=bloom*(.28+.13*uNight);
 if(solar.x>-.3&&solar.x<1.3&&uBasement<.5&&quality>.5){
  vec2 delta=(solar-st)*.022;vec2 p=st;
  float shafts=0.;
  for(int i=0;i<16;i++){p+=delta;shafts+=smoothstep(.76,.99,texture2D(frame,p).r)*float(i+1)*.0012;}
  c+=vec3(1.,.79,.53)*shafts*(1.-smoothstep(0.,.64,length(st-solar)))*(1.-uNight*.8);
 }
 c=(c-.292)*1.141+.292;
 c=mix(vec3(dot(c,vec3(.27,.6,.13))),c,1.09);
 c+=vec3(.016,.024,.032)*(1.-c.r);
 c*=mix(vec3(1.026,1.019,1.047),vec3(1.03,.992,.947),smoothstep(.093,.516,c.r));
 c*=1.-.46*v-.52*v*v;
 c+=vec3(.64,.064,.033)*injury*v*3.+flash*vec3(.40,.32,.16);
 c+=(fract(sin(dot(st,vec2(474.2,261.8)))*2321.73)-.5)*.011;
 gl_FragColor=vec4(c,1.);
}`;
const blurFS=`
varying vec2 st;uniform sampler2D inputMap;uniform vec2 axis;uniform float cutoff;
vec3 bright(vec2 p){vec3 c=texture2D(inputMap,p).rgb;return c*smoothstep(cutoff,cutoff+.24,max(c.r,max(c.b,c.g)));}
void main(){
 vec3 c=bright(st)*.196;
 for(int i=1;i<=5;i++){float k=float(i);
 c+=(bright(st+k*axis)+bright(st-k*axis))*.196*exp(-k*k*.121);}
 gl_FragColor=vec4(c,1.);
}`;



// ---- 02-beacons.js ----
// The nearby glass lanterns use sprites. Below a pixel their glow survives
// in one additive, depth-tested point batch, with no billboard per lamppost.
function distantBeacons(){
 const xyz=[],colour=[],radius=[];
 for(const l of glimmers){
  if(l.area!==surface||l.size<1.21||l.size>=6||l.p.y<.041||l.p.y>104)continue;
  xyz.push(l.p.x,l.p.y,l.p.z);
  colour.push(...rgb(l.c,l.opacity));radius.push(l.size)
 }
 if(!radius.length)return;
 const geometry=new T.BufferGeometry();
 geometry.setAttribute('position',new T.Float32BufferAttribute(xyz,3));
 geometry.setAttribute('hue',new T.Float32BufferAttribute(colour,3));
 geometry.setAttribute('extent',new T.Float32BufferAttribute(radius,1));
 const material=new T.ShaderMaterial({
  uniforms:U,transparent:true,depthWrite:false,blending:T.AdditiveBlending,
  vertexShader:`
   uniform float uDusk,uNight,uBasement,enclosed,viewportY;
   attribute vec3 hue; attribute float extent;
   varying vec3 tint;
   void main(){
    vec4 p=modelViewMatrix*vec4(position,1.);
    float d=length(p.xyz);
    float keep=smoothstep(72.,111.,d)*(1.-smoothstep(268.,519.,d));
    float f=keep*(.38+.731*uDusk+.956*uNight)*(1.-enclosed)*(1.-uBasement);
    tint=f*hue*vec3(1.33,1.,.74);
    gl_PointSize=clamp(viewportY*projectionMatrix[1].y*extent/max(1.,-p.z)*.785,3.,51.);
    gl_Position=f<.01?vec4(3.,3.,3.,1.):projectionMatrix*p;
   }`,
  fragmentShader:`
   varying vec3 tint;
   void main(){
    vec2 t=gl_PointCoord-.5;
    float q=dot(t,t);
    float halo=1.17*exp(-149.*q)+.223*exp(-17.*q);
    gl_FragColor=vec4(tint,halo*(1.-smoothstep(.185,.25,q)));
   }`
 });
 const light=new T.Points(geometry,material);light.frustumCulled=false;
 light.name='云谷 · 远灯';effects.add(light)
}


// ---- 02-interior.js ----
// Only the occupied floor gets a local irradiance field. Store it in one
// texture for the whole session, including the ground shadow under a desk.
// R is diffuse occlusion. GBA store indirect red, green and blue light.
const interiorRes=640;
let litFloor=null;
function initInteriorField(){
 const data=new Uint8Array(interiorRes*interiorRes*4);
 const map=new T.DataTexture(data,interiorRes,interiorRes,T.RGBAFormat);
 map.minFilter=T.LinearMipmapLinearFilter;map.magFilter=T.LinearFilter;
 map.generateMipmaps=true;map.needsUpdate=true;
 uni('roomField',map);uni('roomBasis',new T.Vector4(0,0,0,0))
}
function contact(x,z,w,d,a=.5){
 if(roomBatch){
  const p=rect(x,z,w,d);
  (roomBatch.imprints??=[]).push({...p,weight:a})
 }
}
function updateInteriorField(){
 const p=player.pos,b=indoorNow,axis=U.roomBasis.value;
 const k=b?floorHere(b,p.y):-1;
 const slot=b&&k<b.n?liveFloors.get(b.id+'/'+k):null;
 if(!slot||detail===0||b.kind==='spire'){
  axis.z=0;litFloor=null;return
 }
 if(slot===litFloor)return;
 const side=interiorRes,r=max(0,...b.wings.map(q=>q.len));
 const center=globalAt(b,0,r*.5),span=max(b.w,b.d+r)+5.12,h=b.y[k];
 const step=span/side,px=1/step;
 const map=U.roomField.value,buf=map.image.data;
 const X=x=>(x-center.x)*px+side/2-.5,Z=z=>(z-center.z)*px+side/2-.5;
 buf.fill(0);
 function stain(q,power){
  const x=X(q.x),z=Z(q.z),w=q.w*px,d=q.d*px;
  const weight=round(250*clamp(power));
  const ca=q.ca,sa=q.sa;
  const bl=.393*px;
  const dx=w*abs(ca)+d*abs(sa)+bl,dz=w*abs(sa)+d*abs(ca)+bl;
  const lo=max(0,floor(x-dx)),hi=min(side-1,ceilN(x+dx)),back=max(0,floor(z-dz)),end=min(side-1,ceilN(z+dz));
  for(let j=back;j<=end;j++)for(let i=lo;i<=hi;i++){
   const u=max(0,abs((i-x)*ca-(j-z)*sa)-w),v=max(0,abs((j-z)*ca+(i-x)*sa)-d);
   const amount=1-(u*u+v*v)/(bl*bl);
   if(amount<=0)continue;
   const at=(j*side+i)*4;
   buf[at]=max(buf[at],round(weight*amount*amount))
  }
 }
 const set=new Set();
 for(const [,q] of slot.members){
  if(set.has(q)||q.flag==='door'||q.hi<h+.071||q.lo>h+1.28)continue;
  set.add(q);stain(q,q.lo>h+.31?.762:min(1,.59+(q.hi-h)*.218))
 }
 for(const q of slot.imprints||[])stain(q,q.weight);
 // Keep practicals alight on distant tables after their nearest-light budget
 // has moved to another bay. Smooth, limited range reduces light leaks.
 for(const s of slot.lights){
  const x=X(s.p.x),z=Z(s.p.z),l=clamp(s.size*1.293,1.5,5.11)*px;
  const lo=max(0,floor(x-l)),hi=min(side-1,ceilN(x+l)),back=max(0,floor(z-l)),end=min(side-1,ceilN(z+l));
  const [R,G,B]=rgb(s.c),E=259*s.opacity*clamp(s.size*.418,.61,1.12);
  for(let j=back;j<=end;j++)for(let i=lo;i<=hi;i++){
   const dist=((i-x)**2+(j-z)**2)/(l*l);
   if(dist>=1)continue;
   const at=(j*side+i)*4,weight=E*(1-dist)**2/(1+3.73*dist);
   buf[at+1]=min(255,buf[at+1]+round(R*weight));
   buf[at+2]=min(255,buf[at+2]+round(G*weight));
   buf[at+3]=min(255,buf[at+3]+round(B*weight))
  }
 }
 axis.set(center.x,center.z,1/span,h);
 map.needsUpdate=true;litFloor=slot
}


// ---- 02-render.js ----
let sky,waterMesh,postCam,postScene,screenQuad,post,blur,frameRT,glareA,glareB,mirrorRT,lowShadow,closeShadow,sunCamera,sunLocal,reflectionCam;
let renderDistance=1,detail=1,shadowDirty=true,lastShadow=V(999,999,999),lastMirror=V(999,999,999),lastMirrorQuat=new T.Quaternion(),frameCount=0;
let flash=0,injury=0,lightsOn=[],shadowDecals=[],markerGroup=new T.Group(),bloomGroup=new T.Group(),mirrorNeeded=true;
const screenSize=()=>[innerWidth,innerHeight];
const climates=[
 ['蚀日',0xcbd6db,0x111c2a,0x5d7781,0xffbb79,.00267,.161,.443,-.92,1,0],
 ['清晓',0xffefcf,0x4583aa,0xc1dbe2,0xfff4dc,.00164,-.62,.88,-.46,0,0],
 ['霜月',0x416184,0x0b1533,0x344763,0x90bbff,.0036,-.28,.57,-.92,0,1]
];
function setTime(id){
 atTime=id;const [name,low,high,fog,sun,mist,x,y,z,dusk,night]=climates[id];
 U.skyLow.value=colorV(low);U.skyHigh.value=colorV(high);U.haze.value=colorV(fog);
 U.dayLight.value=colorV(sun).multiplyScalar(night?.44:1);
 U.sunlight.value=V(x,y,z).normalize();U.uDusk.value=dusk;U.uNight.value=night;U.uMist.value=mist;
 shadowDirty=true;mirrorNeeded=true;lastShadow.set(999,999,999)
}
function solidMaterial(inst,c=0xffffff,m='stone',f=1){
 const uniforms={...U,base:{value:colorV(c).multiplyScalar(f)},surfaceID:{value:FORM[m]??m}};
 // Special meshes such as roots and mountain ridges keep their own
 // smaller program. Routed explicitly so new unique meshes can opt in.
 const k=uniforms.surfaceID.value;
 const rich=inst||k===10||k===11||k>=25&&![27,28,34,41,46].includes(k);
 return new T.ShaderMaterial({vertexShader:solidVS,fragmentShader:solidFS,uniforms,defines:rich?{ARCHITECTURE:1}:{},side:T.DoubleSide})
}
function rt(w,h,depth=false,aa=0){
 const t=new T.WebGLRenderTarget(w,h,{depthBuffer:depth,samples:aa});
 if(depth){t.depthTexture=new T.DepthTexture(w,h,T.UnsignedIntType);t.depthTexture.minFilter=T.NearestFilter;t.depthTexture.magFilter=T.NearestFilter}
 return t
}
function initRender(){
 render=new T.WebGLRenderer({canvas:$('view'),antialias:false,powerPreference:'high-performance',alpha:false,stencil:false,preserveDrawingBuffer:false});
 render.debug.onShaderError=(gl,p,vs,fs)=>{let info=gl.getShaderInfoLog(vs)+' '+gl.getShaderInfoLog(fs)+' '+gl.getProgramInfoLog(p);console.error(info);fatal('着色器无法编译 '+info.slice(0,220))};
 render.outputColorSpace=T.LinearSRGBColorSpace;render.autoClear=true;render.info.autoReset=false;
 const rnd=rng(459);let ar=new Uint8Array(512*512);
 for(let i=0;i<ar.length;i++)ar[i]=rnd()*256;
 const noise=new T.DataTexture(ar,512,512,T.RedFormat);
 noise.wrapS=noise.wrapT=T.RepeatWrapping;noise.minFilter=T.LinearMipmapLinearFilter;noise.magFilter=T.LinearFilter;noise.generateMipmaps=true;noise.needsUpdate=true;
 initInteriorField();uni('viewportY',1);
 uni('persona',new T.Vector4(0,0,.68,0));
 uni('lanternMap',null);uni('grainMap',noise);uni('uTime',0);uni('uNight',0);uni('uDusk',0);uni('uMist',.0035);
 uni('skyLow',V());uni('skyHigh',V());uni('haze',V());uni('dayLight',V());uni('sunlight',V());uni('walker',V());
 uni('uBasement',0);uni('uMirror',0);uni('quality',1);uni('enclosed',0);
 lowShadow=rt(detail?4096:2048,detail?4096:2048,true);closeShadow=rt(detail?2048:1024,detail?2048:1024,true);
 sunCamera=new T.OrthographicCamera(-782,782,782,-782,.5,2130);
 sunLocal=new T.OrthographicCamera(-44,44,44,-44,.5,500);
 uni('mapSun',lowShadow.depthTexture);uni('mapNear',closeShadow.depthTexture);uni('sunVP',new T.Matrix4());uni('nearVP',new T.Matrix4());
 uni('reflectVP',new T.Matrix4());uni('mirrorMap',null);
 for(let k of ['surfaceColor','surfaceNormals','storm','leafMap'])uni(k,null);
 uni('emitters',Array.from({length:10},()=>new T.Vector4()));uni('radiance',Array.from({length:10},()=>V()));
 setTime(0);
 mats={solid:solidMaterial(true),lib:new Map(),depth:new T.MeshDepthMaterial({side:T.DoubleSide})};
 sky=new T.Mesh(new T.SphereGeometry(1,48,24),new T.ShaderMaterial({uniforms:U,vertexShader:skyVS,fragmentShader:skyFS,side:T.BackSide,depthWrite:false,depthTest:false}));
 sky.renderOrder=-1000;sky.frustumCulled=false;scene.add(sky);
 reflectionCam=cam.clone();
 postScene=new T.Scene();postCam=new T.OrthographicCamera(-1,1,1,-1,0,1);
 post=new T.ShaderMaterial({vertexShader:postVS,fragmentShader:postFS,uniforms:{...U,solar:{value:new T.Vector2()},clipPlane:{value:new T.Vector2()},frame:{value:null},depth:{value:null},glare:{value:null},pixel:{value:new T.Vector2()},flash:{value:0},injury:{value:0}},depthTest:false});
 blur=new T.ShaderMaterial({vertexShader:postVS,fragmentShader:blurFS,uniforms:{inputMap:{value:null},axis:{value:new T.Vector2()},cutoff:{value:.72}},depthTest:false});
 screenQuad=new T.Mesh(new T.PlaneGeometry(2,2),post);screenQuad.frustumCulled=false;postScene.add(screenQuad);
 effects.add(markerGroup,bloomGroup);
 window.addEventListener('resize',resize);resize()
}
// Kick off linking while the CPU decodes textures and builds the campus.
// Keep programs attached to materials used by the real scene. No hidden
// copy of the campus or the player is submitted to the GPU.
function queuePrograms(){
 const pack=new T.Group(),tile=cube();
 const block=new T.InstancedMesh(tile,mats.solid,1);
 block.instanceColor=new T.InstancedBufferAttribute(new Float32Array([1,1,1]),3);
 pack.add(block);
 figureMaterials();
 const coat=mantleSurface(0x612e37,0);
 for(let material of [paint(0x767854,'grass'),sky.material,personMat,combMat,faceMaterial(),coat,post,blur]){
  pack.add(new T.Mesh(tile,material))
 }
 const ready=render.compileAsync(pack,cam,scene);
 return {ready,finish(){coat.dispose();block.dispose();pack.clear()}}
}
function resize(){
 const [w,h]=screenSize();if(!w||!h)return;
 const maxW=[1280,2240,3840][detail];
 const dpi=devicePixelRatio||1;
 const ratio=min(detail===2?max(dpi,1.42):dpi,maxW/w,4096/h,sqrt([1330000,3990000,7250000][detail]/(w*h)),detail===0?.833:detail===2?2:1.52);
 const W=max(2,floor(w*ratio)),H=max(2,floor(h*ratio));
 cam.aspect=w/h;cam.updateProjectionMatrix();
 if(frameRT&&frameRT.width===W&&frameRT.height===H&&U.quality.value===detail){
  if(phase==='map')drawMap();return
 }
 const shadowSize=detail?4096:2048;
 lowShadow.setSize(shadowSize,shadowSize);closeShadow.setSize(shadowSize/2,shadowSize/2);
 render.setSize(W,H,false);
 for(const t of [frameRT,glareA,glareB,mirrorRT])if(t)t.dispose();
 frameRT=rt(W,H,true,detail===2?4:detail===1?2:0);
 glareA=rt(floor(W/4),floor(H/4));glareB=rt(floor(W/4),floor(H/4));
 mirrorRT=rt(detail?floor(W*.5):2,detail?floor(H*.5):2,true);U.mirrorMap.value=mirrorRT.texture;
 U.viewportY.value=H;U.quality.value=detail;renderDistance=[.65,1,1.35][detail];
 post.uniforms.pixel.value.set(1/W,1/H);post.uniforms.frame.value=frameRT.texture;post.uniforms.depth.value=frameRT.depthTexture;post.uniforms.glare.value=glareB.texture;
 mirrorNeeded=true;shadowDirty=true;
 if(typeof drawMap=='function'&&phase==='map')drawMap()
}
function sunPass(camera,t,anchor,local){
 const delta=local?232:1039;
 camera.position.copy(anchor).addScaledVector(U.sunlight.value,delta);camera.lookAt(anchor);camera.updateMatrixWorld();
 (local?U.nearVP:U.sunVP).value.multiplyMatrices(camera.projectionMatrix,camera.matrixWorldInverse);
 render.setRenderTarget(t);render.render(scene,camera)
}
function shadowPass(){
 let want=lastShadow.distanceToSquared(cam.position)>13*13;
 if(level<0||(!shadowDirty&&!want))return;
 scene.overrideMaterial=mats.depth;effects.visible=actors.visible=sky.visible=waterMesh.visible=false;
 if(shadowDirty){
  for(const c of chunks)c.visible=c.userData.r>=140;
  for(const p of packets)p.o.visible=p.cast;
  sunPass(sunCamera,lowShadow,V(),false);cull()
 }
 lastShadow.copy(cam.position);
 const L=U.sunlight.value,right=up.clone().cross(L).normalize(),skyUp=L.clone().cross(right);
 const anchor=cam.position.clone(),snap=88/closeShadow.width;
 for(let axis of [right,skyUp]){
  const x=axis.dot(anchor);
  anchor.addScaledVector(axis,round(x/snap)*snap-x)
 }
 sunPass(sunLocal,closeShadow,anchor,true);
 scene.overrideMaterial=null;effects.visible=actors.visible=sky.visible=waterMesh.visible=true;shadowDirty=false
}
function reflectPass(){
 if(!detail||level<0||cam.position.y<-.55||indoorsLimit){mirrorNeeded=true;return}
 let nearWater=!indoorNow&&waterField(cam.position.x,cam.position.z)<30;
 const delta=lastMirror.distanceToSquared(cam.position),turn=lastMirrorQuat.angleTo(cam.quaternion);
 if(!nearWater&&!mirrorNeeded&&frameCount%4&&delta<.18&&turn<.027)return;
 if(!mirrorNeeded&&lastMirror.distanceToSquared(cam.position)<.0015&&lastMirrorQuat.angleTo(cam.quaternion)<.004&&frameCount%20)return;
 if(!mirrorNeeded&&detail===1&&frameCount%2&&delta<.25&&turn<.042)return;
 lastMirror.copy(cam.position);lastMirrorQuat.copy(cam.quaternion);mirrorNeeded=false;
 const m=reflectionCam;m.copy(cam,false);m.position.y=-1.24-cam.position.y;
 const forward=cam.getWorldDirection(V());forward.y*=-1;
 m.up.set(0,-1,0);m.lookAt(m.position.clone().add(forward));m.updateMatrixWorld(true);
 U.reflectVP.value.multiplyMatrices(m.projectionMatrix,m.matrixWorldInverse);
 const lower=under.visible;
 under.visible=waterMesh.visible=effects.visible=actors.visible=false;
 mirrorPackets();
 U.uMirror.value=1;U.mirrorMap.value=null;render.setRenderTarget(mirrorRT);render.render(scene,m);U.mirrorMap.value=mirrorRT.texture;
 defaultPackets();under.visible=lower;
 U.uMirror.value=0;waterMesh.visible=actors.visible=effects.visible=true
}
function drawFrame(){
 frameCount++;render.info.reset();cam.updateMatrixWorld();
 U.uTime.value=clockTime;U.walker.value.copy(player.pos);U.uBasement.value=level<0?1:0;
 const lightList=[];
 for(let s of glimmers.concat(localLights))if(s.area.visible&&abs(s.p.y-cam.position.y)<7){
  let d=s.p.distanceToSquared(cam.position);if(d<1600)lightList.push({s,d})
 }
 lightList.sort((x,y)=>x.d-y.d);
 for(let j=0;j<10;j++){
  const a=lightList[j]?.s,pt=U.emitters.value[j],col=U.radiance.value[j];
  if(!a){pt.set(0,0,0,0);col.set(0,0,0);continue}
  pt.set(a.p.x,a.p.y,a.p.z,clamp(a.size*3.6,5,13));let outer=sqrt(lightList[10]?.d||1600),d=sqrt(lightList[j].d);
  const coverage=smooth((outer-d)/max(1.53,min(7.6,outer*.47)))*smooth((7-abs(a.p.y-cam.position.y))/1.36);
  col.set(...rgb(a.c,a.opacity*1.78*coverage))
 }
 updateInteriorField();renderFace(hero);cull();shadowPass();reflectPass();
 render.setRenderTarget(frameRT);render.render(scene,cam);finishFrame(false)
}
function finishFrame(studio){
 screenQuad.material=blur;
 blur.uniforms.axis.value.set(1/glareA.width,0);blur.uniforms.cutoff.value=.74;blur.uniforms.inputMap.value=frameRT.texture;
 render.setRenderTarget(glareA);render.render(postScene,postCam);
 blur.uniforms.axis.value.set(0,1/glareA.height);blur.uniforms.cutoff.value=-1;blur.uniforms.inputMap.value=glareA.texture;
 render.setRenderTarget(glareB);render.render(postScene,postCam);
 const u=post.uniforms,v=studio?fitting.cam:cam;
 u.clipPlane.value.set(v.near,1-v.near/v.far);
 const sun=cam.position.clone().addScaledVector(U.sunlight.value,800).project(cam);
 u.solar.value.set(!studio&&sun.z<1?.5+sun.x*.5:-2,.5+sun.y*.5);u.flash.value=studio?0:flash;u.injury.value=studio?0:injury;
 screenQuad.material=post;render.setRenderTarget(null);render.render(postScene,postCam)
}
function cull(){
 const p=cam.position;
 for(let c of chunks){
  if(!c.parent.visible)continue;
  const b=c.boundingSphere;
  c.visible=p.distanceToSquared(b.center)<(c.userData.r*renderDistance+b.radius)**2
 }
 mainPackets();
 for(let s of signs)if(s.o)s.o.visible=s.area.visible&&p.distanceToSquared(s.p)<s.r*s.r;
 for(let s of lightsOn)s.o.visible=s.area.visible&&p.distanceToSquared(s.p)<(s.size>6?280:86)**2;
 for(let s of shadowDecals)s.o.visible=s.area.visible&&p.distanceToSquared(s.p)<(65+s.w)**2
}
const signCache=new Map();
// A label is shared between open floors. Release its texture after the last
// floor using it streams out. Static site markers keep their one reference.
function releaseSign(mat){
 const key=mat?.userData?.signKey;
 if(!key||--mat.userData.signRefs>0)return;
 signCache.delete(key);
 mat.uniforms.tex.value.dispose();
 mat.dispose()
}
function signMat(s){
 const key=[s.text,s.sub,s.fg,s.bg,s.edge,round(s.w/s.h*12)].join('+');
 if(signCache.has(key)){
  const m=signCache.get(key);m.userData.signRefs++;return m
 }
 const w=clamp(round(s.w/s.h*160),128,1280),h=round(w*s.h/s.w),c=makeCanvas(w,h),g=c.getContext('2d');
 if(s.bg){g.fillStyle=s.bg;g.fillRect(0,0,w,h)}
 if(s.edge){g.strokeStyle=s.fg;g.lineWidth=2;g.strokeRect(5,5,w-10,h-10)}
 g.textAlign='center';g.textBaseline='middle';g.fillStyle=s.fg;
 const size=min(h*(s.sub?.5:.7),w*.86/(s.text.length*.95));
 g.font='600 '+size+'px "FangSong","Songti SC","SimSun",serif';
 g.fillText(s.text,w*.5,s.sub?h*.388:h*.52,w*.9);
 if(s.sub){
  g.font='500 '+min(.172*h,w*1.38/s.sub.length)+'px Georgia, "Microsoft YaHei",serif';
  g.fillText(s.sub,w*.5,h*.765,w*.88)
 }
 const mat=new T.ShaderMaterial({uniforms:{...U,tex:{value:texture(c)}},vertexShader:`varying vec2 st;varying vec3 p;void main(){st=uv;p=(modelMatrix*vec4(position,1.)).xyz;gl_Position=projectionMatrix*viewMatrix*vec4(p,1.);}`,
 fragmentShader:shaderHead+`varying vec2 st;varying vec3 p;uniform sampler2D tex;void main(){vec4 s=texture2D(tex,st);if(s.a<.4)discard;gl_FragColor=vec4(fogged(s.rgb,p,length(cameraPosition-p)),1.);}`});
 mat.userData.signKey=key;mat.userData.signRefs=1;
 signCache.set(key,mat);return mat
}
function radialMap(kind){
 const c=makeCanvas(128,128),g=c.getContext('2d'),a=g.createRadialGradient(64,64,0,64,64,64);
 for(let i=0;i<=16;i++){let u=i/16;a.addColorStop(u,'rgba(255,255,255,'+(kind?pow(1-u,3.2):pow(1-u*u,2.6))+')')}
 g.fillStyle=a;g.fillRect(0,0,128,128);return texture(c)
}
let glowTex,shadeTex;
function sprite(size,c,opacity,parent=bloomGroup){
 glowTex??=radialMap(true);
 const o=new T.Sprite(new T.SpriteMaterial({map:glowTex,color:new T.Color(...rgb(c)),transparent:true,opacity,blending:T.AdditiveBlending,depthWrite:false}));
 o.scale.setScalar(size);parent.add(o);return o
}
function shadowPlane(w,d,opacity,parent=effects){
 shadeTex??=radialMap(false);
 const o=new T.Mesh(G('plane',()=>new T.PlaneGeometry()),new T.MeshBasicMaterial({map:shadeTex,color:0x070613,transparent:true,opacity,depthWrite:false,polygonOffset:true,polygonOffsetFactor:-1}));
 o.scale.set(w,d,1);o.rotation.x=-PI/2;parent.add(o);return o
}
// Low frequency light spilled by lamps and braziers. A stable shared atlas
// covers the whole site, including lights outside the ten moving specular slots.
function bakeLanterns(){
 const n=1536,m=1280/n,bytes=new Uint8Array(n*n*4);
 function paint(c,r,s,x,z){
  const q=x/m+n*.5-.5,p=z/m+n*.5-.5;
  const [R,G,B]=rgb(c),t=r/m;
  for(let j=max(0,floor(p-t));j<=min(n-1,p+t);j++){
   for(let i=max(0,floor(q-t));i<=min(n-1,q+t);i++){
    const d2=((i-q)**2+(j-p)**2)/(t*t);
    if(d2>=1)continue;
    const l=255*s*(1-d2)**2/(1+5.26*d2);
    const k=(i+j*n)*4;
    bytes[k]=min(255,bytes[k]+round(l*R));
    bytes[k+1]=min(255,bytes[k+1]+round(l*G));
    bytes[k+2]=min(255,bytes[k+2]+round(l*B))
   }
  }
 }
 for(let s of glimmers){
  if(s.area!==surface||s.p.y<.01||s.p.y>9.65||s.size<.91)continue;
  const h=s.p.y,energy=clamp(s.size*.337,.2,1.25)*s.opacity*(1.-.64*smooth((h-3.12)/6.5));
  paint(s.c,clamp(3.441+s.size*1.86+h*.25,4.23,14.19),energy*.839,s.p.x,s.p.z)
 }
 for(let b of buildings){
  const f=b.kind;
  if(f==='spire'||f==='villa')continue;
  const c=guild[sealIndex(b)][4];
  const radius=f==='college'?12.11:f==='food'?9.26:7.13;
  for(let s of [-1,1]){
   const q=globalAt(b,s*min(b.w*.27,3.89),b.d*.5+2.624);
   paint(c,radius,f==='college'?.426:.273,q.x,q.z)
  }
 }
 paint(0xffab39,49,.361,TREE.x,TREE.z);
 const t=new T.DataTexture(bytes,n,n,T.RGBAFormat);
 t.minFilter=T.LinearMipmapLinearFilter;t.magFilter=T.LinearFilter;
 t.generateMipmaps=true;t.needsUpdate=true;U.lanternMap.value=t
}
function decals(){
 bakeLanterns();distantBeacons();
 for(let s of signs){
  if(s.o)continue;
  const o=new T.Mesh(G('plane',()=>new T.PlaneGeometry()),signMat(s));o.position.copy(s.p);o.rotation.y=s.a;o.scale.set(s.w,s.h,1);markerGroup.add(o);s.o=o
 }
 for(let s of glimmers){
  if(s.o)continue;
  s.o=sprite(s.size,s.c,s.opacity);s.o.position.copy(s.p);lightsOn.push(s)
 }
 for(let s of shadows){
  if(s.o)continue;
  s.o=shadowPlane(s.w,s.d,s.opacity);s.o.position.copy(s.p);s.o.rotation.order='YXZ';s.o.rotation.y=s.angle;shadowDecals.push(s)
 }
}



// ---- 02-surfaces.js ----
// Texture arrays share one shader across architecture and articulated meshes.
async function loadSurfaces(){
 const entries=['paving','crack','ground','masonry','bark','rust','fabric'];
 const load=async id=>{
  const img=new Image();img.src=photo[id];await img.decode();delete photo[id];return img
 };
 const decoded=new Map(Object.keys(photo).map(id=>[id,load(id)]));
 const n=1024,c=makeCanvas(n,n),ctx=c.getContext('2d',{willReadFrequently:true});
 for(let side of ['','N']){
  const data=new Uint8Array(n*n*4*entries.length);
  for(let i=0;i<entries.length;i++){
   const im=await decoded.get(entries[i]+side);
   $('bar').style.width=(7+(side?7:0)+i*.64)+'%';
   ctx.drawImage(im,0,0,n,n);
   data.set(ctx.getImageData(0,0,n,n).data,i*n*n*4)
  }
  const t=new T.DataArrayTexture(data,n,n,entries.length);t.format=T.RGBAFormat;
  t.wrapS=t.wrapT=T.RepeatWrapping;t.anisotropy=6;t.generateMipmaps=true;t.magFilter=T.LinearFilter;t.minFilter=T.LinearMipmapLinearFilter;t.needsUpdate=true;
  U[side?'surfaceNormals':'surfaceColor'].value=t
 }
 const env=await decoded.get('sky'),pano=new T.Texture(await createImageBitmap(env,{resizeWidth:4096,resizeHeight:2048,resizeQuality:'high'}));
 pano.wrapS=T.RepeatWrapping;pano.wrapT=T.ClampToEdgeWrapping;pano.needsUpdate=true;U.storm.value=pano;
 const threeChannels=await colors;
 if(threeChannels.length!==384*456*3)throw Error('角色材质长度不匹配，请重新载入');
 const rgba=new Uint8Array(384*456*4);
 for(let a=0,b=0;a<threeChannels.length;a+=3,b+=4){
  rgba[b]=threeChannels[a];rgba[b+1]=threeChannels[a+1];rgba[b+2]=threeChannels[a+2];rgba[b+3]=255
 }
 const atlas=new T.DataTexture(rgba,384,456,T.RGBAFormat);atlas.flipY=false;atlas.colorSpace=T.NoColorSpace;
 atlas.minFilter=T.LinearMipmapLinearFilter;atlas.magFilter=T.LinearFilter;atlas.generateMipmaps=true;
 atlas.anisotropy=8;atlas.needsUpdate=true;uni("pigment",atlas);U.leafMap.value=twigTexture()
}
function twigTexture(){
 const c=makeCanvas(768,768),p=c.getContext('2d'),rand=rng(251);
 function line(x,y,X,Y,w){p.strokeStyle='#514b42';p.lineWidth=w;p.beginPath();p.moveTo(x,y);p.lineTo(X,Y);p.stroke()}
 function shoot(x,y,a,len,steps){
  let X=x,Y=y;
  for(let i=0;i<steps;i++){
   let b=a+.35*(rand()-.5),u=X+sin(b)*len/steps,v=Y-cos(b)*len/steps;
   line(X,Y,u,v,(steps-i)*.48);X=u;Y=v;
   for(let s of [-1,1]){
    let b=a+s*(.54+rand()*.71),D=len*(.13+.17*rand())*(1-i*.057);
    let x=X+D*sin(b),y=Y-D*cos(b);line(X,Y,x,y,1.33);
    for(let k=0;k<8;k++){
     let f=.21+.87*rand(),z=b+(k%2?1:-1)*(.29+rand()*.99);
     p.save();p.translate(mix(X,x,f),mix(Y,y,f));p.rotate(z);p.scale(.41+rand()*.86,.52+rand()*.68);
     p.beginPath();p.moveTo(0,0);p.bezierCurveTo(-14,-11,-8,-26,0,-35);p.bezierCurveTo(6,-29,11,-11,0,0);
     let grey=round(105+rand()*145);p.fillStyle='rgb('+grey+','+grey+','+grey+')';p.fill();p.restore()
    }
   }
  }
 }
 for(let i=0;i<13;i++)shoot(384+rd(-20,20),398+rd(-20,20),i*TAU/13,222+rand()*115,7);
 const t=texture(c);t.anisotropy=4;return t
}


// ---- 02-visibility.js ----
// Distance tiers for static geometry. Collision, doors and the streamed rooms
// are never removed by a graphics setting. The reflection has its own budget.
const packets=[],undergroundPackets=[];
let indoorsLimit=0;
function sortScenery(){
 // All stone sections and cables in the lower vault are immobile.
 for(const o of under.children){
  if(!o.isMesh||o.userData.movable)continue;
  const shape=o.isInstancedMesh?o:o.geometry;
  if(!shape.boundingSphere)shape.computeBoundingSphere();
  if(!Number.isFinite(shape.boundingSphere?.radius))continue;
  o.updateMatrix();
  const s=shape.boundingSphere.clone().applyMatrix4(o.matrix);
  undergroundPackets.push({o,center:s.center,r:s.radius})
 }
 const shapeNames=new Map();
 for(let [key,geo] of geometries)shapeNames.set(geo.attributes.position,key);
 for(let o of surface.children){
  if(!o.isMesh||o.userData.movable)continue;
  let geometry=o.geometry,kind=shapeNames.get(geometry.attributes.position)||'solid';
  const batch=o.isInstancedMesh,extra=o.userData.r||0;
  let region=0,refl=0,hero=false,leaf=false,cast=true;
  if(!batch){
   if(o.material?.uniforms?.surfaceID===undefined)continue;
   if(!geometry.boundingSphere)geometry.computeBoundingSphere();
   const id=o.material.uniforms.surfaceID.value;
   if(id===34)hero=true;
   else if(o.userData.rootWidth){
    const width=o.userData.rootWidth;
    region=width>1.79||id===27?1380:width>.527?426:width>.223?258:width>.051?158:91;
    refl=width>.37?274:119;
    if(width<.08)cast=false
   }else if(id===13)region=246;
   else if(kind==='solid'&&(id===4||id===46)&&geometry.boundingSphere.radius<4.1)region=162;
   else if(o.userData.terrain){region=1117;refl=151;cast=false}
   else if(o.name.startsWith('铺装')){hero=true;refl=125;cast=false}
  }else{
   let f=geometry.attributes.finish,largest=0,bulk=0;
   for(let i=0;i<o.count;i++){
    const w=abs(f.getY(i)),h=abs(f.getZ(i)),d=abs(f.getW(i)),big=max(w,h,d);
    largest=max(big,largest);bulk=max(bulk,min(max(w,h),max(h,d),max(w,d)))
   }
   leaf=kind==='canopy';
   if(leaf){region=1392;refl=396}
   else if(kind.startsWith('relic-leadwork')){
    region=largest<1.43?64:largest<4.95?114:151;
    cast=false;refl=largest<1.43?35:82
   }else if(kind.startsWith('relic-')){
    region=largest<.562?95:largest<1.423?136:largest<4.78?226:largest<9.83?349:642;
    refl=largest<1.7?72:174;
    cast=largest>2
   }else if(kind[0]==='t'&&kind!=='tufts'){
    region=largest<.31?83:largest<.71?133:largest<1.69?217:432;
    refl=115;cast=largest>.78
   }else if(kind[0]==='o'){
    region=largest<.24?74:largest<.792?156:largest<2.06?225:741;
    cast=largest>.33;refl=169
   }else if(kind[0]==='c'&&!leaf){
    region=bulk<.073?116:bulk<.16?188:largest<7.35?326:bulk<.76?458:908;
    cast=bulk>.117;refl=bulk<.45?162:262
   }else if(kind==='box'){
    // One cell may hold both structural slabs and tiny glazing bars.
    region=bulk<.2?179:bulk<.621?302:largest<7?468:1400;
    cast=bulk>.15;refl=bulk<.64?169:383
   }
  }
  let b=batch?o.boundingSphere:geometry.boundingSphere;
  if(!b||!Number.isFinite(b.radius))continue;
  const center=b.center.clone().add(o.position);
  const reach=extra?min(region||extra,extra):region||1383;
  packets.push({o,center,r:b.radius,reach,water:min(refl||360,reach),
    cast:cast&&reach>87,main:true,leaf,hero,extra})
 }
}
function enclosedRadius(){
 if(level<0)return 74;
 const p=cam.position,b=indoorNow;
 if(p.y>161||!b||b.kind==='spire'||!boundsB(b,p.x,p.z,-.464)||p.y>b.H-.42){
  if(p.y<13.64&&p.y>1&&hypot(p.x-hallX,p.z-hallZ)<28.4&&hypot(player.pos.x-hallX,player.pos.z-hallZ)<29)return 135;
  return 0
 }
 if(b.kind==='library'&&!tierContains(b,floorHere(b,p.y),localAt(b,p.x,p.z),-.81))return 0;
 // Looking through a real opening must reveal the exterior. The upper labs
 // have a line of sight into the academic ring.
 if(b.kind==='lab'||b.kind==='college'||b.kind==='library'){
  if(b.kind==='college'&&fixedEntry.doors.some(d=>d.id.startsWith(b.id+'.loggia.')&&abs(d.floor-p.y)<4.53&&(d.opening||d.value>.01)))return 0;
  const q=localAt(b,p.x,p.z);
  if(b.kind==='lab'&&abs(q.z)<3.344&&b.joinSide*q.x>b.w/2-14.6||b.kind==='college'&&p.y<4.11&&abs(q.z)<4.5)return 0;
  if(b.kind==='library')return 0
 }
 const door=mainDoors.get(b.id);
 if(p.y<4.63&&door&&(door.value>.01||door.opening))return 0;
 return max(62,max(b.w,b.d)+6)
}
function mainPackets(){
 const camera=cam.position;
 indoorsLimit=enclosedRadius();
 U.enclosed.value=indoorsLimit?1:0;
 if(under.visible)for(const p of undergroundPackets){
  const limit=min(173,(p.o.userData.r||180)*renderDistance);
  p.o.visible=camera.distanceToSquared(p.center)<(limit+p.r)**2
 }
 const aerial=clamp((camera.y-48)/211);
 const base=renderDistance+.491*aerial;
 for(const p of packets){
  const d2=camera.distanceToSquared(p.center);
  let maxD=p.hero?1618:p.reach*base;
  if(indoorsLimit>0)maxD=min(maxD,indoorsLimit);
  p.main=d2<(maxD+p.r)**2;
  if(p.o.userData.terrain&&level<0&&camera.y<-2.9&&player.pos.y<-2.9)p.main=false;
  p.o.visible=p.main;
  if(p.main&&p.o.geometry.userData.crownIndices){
   const g=p.o.geometry,n=g.userData.crownIndices;
   // Hysteresis prevents toggling profiles while the camera is breathing.
   const horizon=(g.drawRange.start?282:310)*base+p.r;
   if(d2>horizon*horizon)g.setDrawRange(n,g.index.count-n);
   else g.setDrawRange(0,n)
  }
  if(p.main&&p.leaf){
   const d=(sqrt(d2)-p.r)/base;
   p.o.geometry.setDrawRange(0,d>427?72:d>242?108:d>151?162:252)
  }
 }
}
function mirrorPackets(){
 const pos=cam.position;
 for(let p of packets){
  if(!p.main)continue;
  if(p.hero||pos.distanceToSquared(p.center)<(p.r+p.water*(detail===2?1.287:.933))**2){
   if(p.leaf)p.o.geometry.setDrawRange(0,min(p.o.geometry.drawRange.count,96))
  }else p.o.visible=false
 }
}
function defaultPackets(){
 for(const p of packets){
  p.o.visible=p.main;
  if(p.leaf&&p.main){
   const d=(cam.position.distanceTo(p.center)-p.r)/(renderDistance+.491*clamp((cam.position.y-48)/211));
   p.o.geometry.setDrawRange(0,d>427?72:d>242?108:d>151?162:252)
  }
 }
}


// ---- 03-garden.js ----
const STONE=0xc8bda7,IVORY=0xe4decb,INK=0x2a3035,BRASS=0xb58a51,GLASS=0x365560,BLUE=0x3c5c68,GOLD=0xffcf72,MINT=0x91f8f3,SOIL=0x777251,RED=0x995448;
const foliageColors=[0x647448,0x455f44,0x8a8546,0x617956,0xa79c53,0x588274,0xbd723c];
function pineCone(){
 return G('canopy',()=>{
  let v=[],u=[],ix=[];const r=rng(182);
  for(let i=0;i<42;i++){
   const a=i*2.399,h=(i+.5)/42*2-1,d=sqrt(1-h*h),c=V(d*sin(a)*.82,h*.75,d*cos(a)*.82),
   n=V(d*sin(a)+r()-.5,h*.46+.3+r()*.4,d*cos(a)+r()-.5).normalize(),
   p=n.clone().cross(up).normalize().multiplyScalar(.34+r()*.48),q=p.clone().cross(n).multiplyScalar(.82);
   for(let j=0;j<4;j++){
    let f=j==0||j==3?-1:1,g=j>=2?1:-1;
    v.push(...c.clone().addScaledVector(p,f).addScaledVector(q,g).toArray());u.push((f+1)/2,(g+1)/2)
   }
   let k=((i*23)%42)*4;ix.push(k,k+2,k+1,k,k+3,k+2)
  }
  return polygonGeo(v,ix,u)
 })
}
function crown(x,y,z,r,h,c){
 batch(pineCone(),xyz(x,y,z),rot(rd(0,TAU),rd(-.35,.35)),r,h,r*.92,c,'leaf')
}
const trunkColor=0x514339;
function tree(x,z,h=8,c=pick(foliageColors),shape=0){
 const slender=shape===1,rad=(slender?.014:.023)*h;
 let dx=rd(-.07,.07)*h,dz=rd(-.06,.06)*h;
 let mid=[x+dx*.3,h*.34,z+dz*.3],tip=[x+dx,h*.87,z+dz];
 rod([x,-.05,z],mid,rad,trunkColor,'bark',.75,8);rod(mid,tip,rad*.75,trunkColor,'bark',.2,7);
 block(x,z,rad*1.6,rad*1.6,0,h*.52,0,'tree');
 groundShadow(x,z,h*.72,h*.63,.45,.068);
 const start=rd(0,TAU),nb=slender?6:8;
 for(let j=0;j<nb;j++){
  const a=start+j*2.399,k=j/nb,t=h*(.54+.41*k),w=(1-k*.52)*h*(slender?.105:.286)*rd(.66,1.19);
  const tx=x+dx*k+w*sin(a),tz=z+dz*k+w*cos(a),b=[x+dx*(.22+k*.52),h*(.31+.39*k),z+dz*(.22+k*.52)],
  b1=[mix(b[0],tx,.55),t*.8,mix(b[2],tz,.55)],b2=[tx,t,tz];
  near(165,()=>{rod(b,b1,rad*.49,trunkColor,'bark',.65,5);rod(b1,b2,rad*.33,trunkColor,'bark',.2,5)});
  crown(tx,t,tz,h*(slender?.116:.191)*rd(.8,1.17),h*(slender?.22:.123),tint(c,rd(.8,1.19)));
 }
 near(55,()=>{
  for(let j=0;j<4;j++){let a=start+j*1.57;rod([x,.56,z],[x+sin(a)*rad*3,.002,z+cos(a)*rad*3],rad*.66,trunkColor,'bark',.12,5)}
 })
}
function bush(x,z,r=1,c=0x6b784e,y=0){
 near(126,()=>{crown(x,y+r*.47,z,r,r*.61,c);crown(x+r*.43,y+r*.69,z+r*.23,r*.73,r*.57,tint(c,1.17))})
}
function tuftGeo(long){
 return G(long?'reeds':'tufts',()=>{
  let v=[],u=[],ix=[];const r=rng(long?152:142);
  for(let j=0;j<89;j++){
   let a=r()*TAU,b=r()**.67*1.211,x=sin(a)*b,z=cos(a)*b,h=(.11+r()*.27)*(long?2.707:1)*(1.088-b*.253),
    t=r()*TAU,w=(.006+.015*r())*(long?1.279:1),k=j*5;
   let bend=h*(.118+.285*r()),dx=sin(a)*bend-.021,dz=cos(a)*bend+.023;
   for(let q=0;q<=1;q++){
    const p=q*.564,X=x+dx*p*p,Z=z+dz*p*p;
    for(let s of [-1,1]){
     v.push(X+s*sin(t)*w*(1-p*.76),p*h,Z+s*cos(t)*w*(1-p*.76));
     u.push((s+1)*.5,p)
    }
   }
   v.push(x+dx,h,z+dz);u.push(.5,1);ix.push(k,k+1,k+2,k+2,k+1,k+3,k+2,k+3,k+4)
  }
  return polygonGeo(v,ix,u)
 })
}
function tuft(x,z,r=1,c=0x8a924c,tall=false,y=0){
 near(tall?118:57,()=>batch(tuftGeo(tall),xyz(x,y,z),rot(rd(0,TAU)),r,r*rd(.8,1.28),r,c,'reed'))
}
function garden(x,z,w,d,col=0x748354,h=6,treeColor=0){
 pad(x,z,w,d,col,'grass',0,.061);
 if(treeColor)tree(x,z,h,treeColor);
 for(let i=0;i<w*d/6;i++){
  let a=x+rd(-.5,.5)*w,b=z+rd(-.5,.5)*d;
  if(choose(.09))bush(a,b,rd(.54,1.2),tint(col,rd(.9,1.3)));else tuft(a,b,rd(.4,1.05),tint(col,rd(.8,1.4)),false,.06)
 }
}
function flowerBed(x,z,w,d,c=0xd7805e){
 garden(x,z,w,d,0x5c734e);
 near(55,()=>{
 for(let i=0;i<w*d*4;i++){
  const a=x+rd(-.47,.47)*w,b=z+rd(-.47,.47)*d,h=rd(.23,.51);
  rod([a,.04,b],[a+.1,h,b],.012,0x596d46,'reed',.6,4);
  oval(a+.1,h,b,.066,.05,.066,tint(c,rd(.8,1.16)),'raw',0,0,0,0)
 }})
}
function bench(x,z,r=0){
 frame(x,z,r,()=>{
  near(80,()=>{
   for(let s of [-.92,.92]){box(s,.29,0,.115,.58,.67,INK,'metal');box(s,.77,-.27,.104,.63,.09,INK,'metal')}
   for(let i=0;i<4;i++)box(0,.57,.25-i*.17,2.33,.078,.146,0x9b6542,'wood');
   for(let i=0;i<3;i++)box(0,.78+i*.151,-.285,2.33,.126,.071,0xb1784e,'wood')
  });
  groundShadow(0,0,3.3,1.7,.48,.086);
  block(0,0,2.23,.69,0,1.05)
 })
}
function lamp(x,z,tall=4.5,light=GOLD){
 near(155,()=>{
  cyl(x,tall*.48,z,.066,tall*.96,0x2d3a39,'metal',8,.81);
  cyl(x,.22,z,.139,.44,0x4b4e49,'metal',8,.75);
  cyl(x,tall-.04,z,.145,.68,light,'lit',8,1.2);
  cyl(x,tall+.32,z,.237,.074,0x423935,'metal',8,.8);
  cyl(x,tall-.37,z,.189,.12,BRASS,'metal',8,1.1);
  glow(x,tall,z,2.85,light,.62);
  near(57,()=>{
   for(let j=0;j<4;j++){
    let a=TAU*j/4+.39;
    box(x+.153*sin(a),tall-.029,z+.153*cos(a),.017,.674,.022,0x452f25,29,a);
    line([x+.206*sin(a),tall+.366,z+.206*cos(a)],[x,tall+.582,z],.031,.042,BRASS,29)
   }
   cyl(x,tall+.567,z,.031,.232,0x8b6543,'metal',7,.14);
   for(let h of [.121,.391,tall-.602,tall-.439])cyl(x,h,z,h<1?.16:.12,.05,BRASS,29,8,.82)
  })
 })
}
function bicycle(x,z,r=0){
 frame(x,z,r,()=>near(40,()=>{
  for(let s of [-.59,.59]){
   ring(s,.353,0,.334,.069,INK,'raw',0,0,0,24);
   for(let j=0;j<6;j++)rod([s,.355,0],[s+.318*sin(j*PI/3),.355+.318*cos(j*PI/3),0],.007,0x948f78)
  }
  for(let a of [[-.59,.35,0, .01,.35,0],[.01,.35,0,-.21,.86,0],[-.59,.35,0,-.18,.77,0],[-.18,.77,0,.43,.83,0],[.43,.83,0,.59,.35,0],[.43,.83,0,.01,.35,0],[.59,.35,0,.344,1.02,0],[.35,1.02,-.25,.35,1.02,.25]])rod(a.slice(0,3),a.slice(3),.024,0x8a7152);
  box(-.21,.91,0,.26,.077,.166,INK,'raw');
  groundShadow(0,0,2.28,1,.47,.08)
 }))
}
function debris(x,z,r=6,n=18){
 near(54,()=>{for(let i=0;i<n;i++){
  const a=rd(0,TAU),d=rd(0,r),s=rd(.05,.34),X=x+sin(a)*d,Z=z+cos(a)*d;
  if(choose(.24))box(X,.074,Z,s*.95,.012,s*1.41,0xddd2ac,'cloth',a,rd(-.1,.1));
  else oval(X,.03,Z,s,s*.51,s*.73,pick([0x655c52,0x847971,0x968577,0xbb9c5f]),'stone',a,a,0,0)
 }})
}
function rock(x,z,s,y=0){
 oval(x,y,z,s,.65*s,s*.86,pick([0x747263,0x59594e,0x8e8878]),'stone',rd(0,6.28),rd(-.6,.6),rd(-.4,.4),0)
}
// Irregular geodes. An offset termination, a fractured lip and a second
// broad face at the foot replace the seam between the prism and the tip.
function mineralPrism(shape){
 return G('relic-geode'+shape,()=>{
  const vertices=[],coords=[],n=shape===2?7:6;
  const at=(i,k)=>{
   const a=TAU*(i%n)/n,t=sin(a*3+shape*.93),u=cos(2*a+shape*.764);
   const dx=sin(shape*1.71),dz=cos(.784+shape);
   const r=[.843,.989,.836,.681,0][k]*(1+.181*t+.124*u);
   const y=[-.099,.133+.061*t,.631+.083*u+.061*t,.788+.079*t-.063*u,1.][k];
   const j=[0,.018,.212,.37,.73][k];
   return [r*sin(a)+j*dx,y,r*cos(a)+j*dz]
  };
  function tri(a,b,c,x,y,z){
   vertices.push(...a,...b,...c);
   coords.push(x,a[1],y,b[1],z,c[1])
  }
  for(let i=0;i<n;i++){
   for(let k=0;k<4;k++){
    const a=at(i,k),b=at(i+1,k),c=at(i+1,k+1),d=at(i,k+1);
    tri(a,b,c,0,1,k===3?.61:1);
    if(k!==3)tri(a,c,d,0,1,0)
   }
   tri(at(i+1,0),at(i,0),[0,-.099,0],1,0,.5)
  }
  return polygonGeo(vertices,null,coords)
 })
}
function crystal(x,y,z,h,r,c=0x83eeff,a=0,rx=.21){
 const p=xyz(x,y,z),q=rot(angle+a,rx,0);
 const shape=abs(round(3.18*x+4.73*z+2.31*y+17.71*h))%4;
 batch(mineralPrism(shape),p,q,r,h,r,c,42);
 if(h>3)glow(x+sin(a)*sin(rx)*h*.68,y+h*.68,z+cos(a)*sin(rx)*h*.68,h*.83,c,.22)
}
function cluster(x,z,h,c=0x74e9ff,y=0){
 for(let i=0;i<10;i++){
  let a=TAU*i/10,d=h*rd(.02,.143);
  crystal(x+d*sin(a),y,z+d*cos(a),i===0?h:h*rd(.18,.74),h*rd(.035,.083),tint(c,rd(.79,1.15)),a,i===0?.07:rd(.13,.85))
 }
 if(h>3&&y<.6)block(x,z,h*.23,h*.23,0,h*.32)
}



// ---- 01-heritage.js ----
const collegeData=[
 [0,0,'α','合众 · 思源','秋之院',0xb99a45,0xe7a736,0xffbd4a,'金叶','植树合照的背面写着「一个都别少」。最边上的同学只拍进来一只手。那只手里，正握着一棵小小的树苗。'],
 [0,0,'β','求真 · 勇气','春之院',0x54765e,0x83ad57,0x67e7ad,'新芽','被子上长出一棵小树。有人小心地将被角掀起一点，让第二片叶子能够够到清晨的太阳。'],
 [0,0,'γ','开放 · 包容','夏之院',0x9b4e48,0xb33d2c,0xf48155,'谢幕','排练单上最后一项是谢幕。一个演员在旁边写道，「那就麻烦最后离开的人，把掌声也关掉吧。」'],
 [0,0,'δ','深新 · 持力','冬之院',0x4d6d91,0xabbfd4,0x7cdbff,'未熄的灯','夜里十一点差一分。两只枕头并排放着。睡在靠窗那张床上的人，已经等了三百年的一分钟。']
];
const storyFloors=[
 ['一把折伞','暖水瓶','磨损的借书证','未冲洗的胶卷','点名册'],
 ['晨光','窗台花盆','通知单','叶脉','新生名册'],
 ['节目单','旧唱片','破碎的面具','排练笔记','终场铃'],
 ['熄灯通知','夜读灯','两个姓名','巡查手册','留给室友的信']
];
const roomTales=[
 ['伞面上写着全宿舍的名字。下雨时它总是被最后一个出门的人拿走。','八个杯子围成一圈。杯沿还冒着热气。','这本书曾经被四个人轮流借走。最后一次，四个人一起出现在了借书证上。','透过灯光，你发现合影里的人全都背对着镜头，看着窗外。','最后一页是空的。签到笔下压着一道鲜明的指印。'],
 ['“五分钟，再睡五分钟。” 日光带着灰尘，在这五分钟里一寸也没有移动。','花盆侧面裂开了。裂缝里长出的不是根，是一截翠绿的新芽。','禁止将大型植物带入宿舍。通知下方，植物已经代替学生签了字。','它们沿着排水管缓慢上楼，在每个洗手池里停留片刻。','第一个报道的学生在名册上画了一片小叶子。后来，每个名字都开了花。'],
 ['今晚演出延期，时间另行通知。背面写着同样一句话，字迹已经褪尽。','针尖卡在最初的旋律。演出结束前，它会一直这样等下去。','面具碎成了两半。一半还在笑，另一半认真地听。','从第三小节重新开始。指挥停下时，所有人都要假装没有听见雨声。','绳索已经断了。你伸手摸到铜铃的那一瞬，整栋楼轻轻震动。'],
 ['寝室内请于二十三时前熄灯。通知底端，有人用力地把“前”字划去了。','灯泡没有灯丝，光从一封反复折过的家信里透出来。','两个姓名刻在同一串钥匙上。第三把钥匙比其余两把都新。','查寝员画了很长一列对勾。走廊最后一间房，他始终没有敲门。','“我把灯留着，回来时小声点。” 写信的人把纸从门缝里推了出去，等着有人再推回来。']
];
function arch(x,y,z,r,c,thick=.22,segments=14){
 for(let j=0;j<segments;j++){
  let a=j*PI/segments,b=(j+1)*PI/segments;
  line([x+cos(a)*r,y+sin(a)*r,z],[x+cos(b)*r,y+sin(b)*r,z],thick,thick,c,'stone')
 }
}
function arcStrip(r,thick,depth,start,span,n=44){
 const v=[],idx=[];
 for(let k=0;k<=n;k++){
  const a=start+k/n*span;
  for(let j=0;j<4;j++){
   let u=r+(j===0||j===3?-1:1)*thick*.5;
   v.push(cos(a)*u,sin(a)*u,(j>=2?1:-1)*depth*.5)
  }
  if(k>0)for(let j=0;j<4;j++){
   let i=k*4+j,l=k*4+(j+1)%4;idx.push(i-4,l-4,i,l-4,l,i)
  }
 }
 return polygonGeo(v,idx)
}
function metalLeaf(x,y,z,w,h,c,tilt=0,a=0){
 const v=[],ix=[];for(let k=0;k<=9;k++){
  const t=k/9,u=w*pow(sin(PI*t),.73);
  v.push(-u+t*t*w*.56,t*h,t*t*w,.56*w*t*t,t*h,t*t*w+w*.55,w*t*t*.56+u,t*h,t*t*w);
  if(k>0){let i=3*k;ix.push(i-3,i-2,i,i-2,i+1,i,i-2,i-1,i+1,i-1,i+2,i+1)}
 }
 const o=solid(polygonGeo(v,ix),c,46);o.position.copy(xyz(x,y,z));o.quaternion.copy(rot(angle+a,tilt));
 if(w>.23)for(let j=1;j<=9;j++){
  const t=j/10;
  obstructLens(V(t*t*w*.56,h*t,t*t*w+.19*w).applyQuaternion(o.quaternion).add(o.position),.93*w*pow(sin(t*PI),.73))
 }
}

function diningTables(x,z,rows,cols,t=0){
 for(let j=0;j<rows;j++)for(let k=0;k<cols;k++){
  let u=(k-(cols-1)*.5)*6.26;
  frame(x+u,z+(j-(rows-1)*.5)*4.24,0,()=>{
   wall(0,.87,0,3.29,.166,1.5,0xc49063,'wood');
   for(let a of [-1,1]){
    box(1.21*a,.4,0,.096,.79,1.22,INK,'metal');
    contact(0,a*1.27,3.18,.507,.61);
    box(0,.47,a*1.27,3.2,.14,.51,0x82573e,'wood');
    for(let q of [-1,1])box(1.27*q,.22,1.27*a,.1,.46,.44,INK,'metal')
   }
   near(48,()=>{
    for(let a of [-1,1]){
     box(a*.85,.993,a*.19,.88,.057,.65,0xb6aea0,'metal');
     cyl(a*.85,1.086,a*.2,.167,.21,IVORY,'stone',10,1.33);
     oval(a*.85,1.2,a*.2,.211,.067,.211,t===2?0xea9151:0xe1d7ba,'stone');
     if(!t)crystal(a*.86,1.2,a*.2,.32,.05,0x99e9df,.4,.2)
    }
    lastSupper(t,j,k,x)
   })
  })
 }
}
function classroom(x,z,rows,cols,lost=0){
 frame(x,z,0,()=>{
  for(let j=0;j<rows;j++)for(let k=0;k<cols;k++){
   let u=(k-(cols-1)*.5)*3.82,v=(j-(rows-1)*.5)*3.02,h=lost&&choose(.44)?rd(.45,1.6):0;
   box(u,.87+h,v,2.07,.13,1.08,0x986c44,'wood',0,0,h*.27);
   for(let b of [-1,1])box(u+.88*b,.43+h,v,.082,.88,.92,INK,'metal');
   box(u,.47,v+.97,1.21,.088,.58,0x65472f,'wood');
   box(u,.89,v+1.25,1.21,.79,.106,0x77695a,'wood');
   block(u,v+.28,2.01,1.86,0,1.4+h);
   near(48,()=>box(u,.962+h,v,.52,.014,.74,0xffedc2,'cloth',rd(-.28,.28)));
   if(h>0)box(u,2.76,v+.15,.44,.032,.64,IVORY,'cloth',h,h)
  }
  wall(0,1.8,-7.4,9.38,3.6,.35,0x3f392e,'wood');
  sign(0,2.13,-7.19,8.8,2.5,lost?'终 级 考 核':'请 将 姓 名 写 在 左 上 角','09 : 00     —     11 : 00',0,'#f5eed5','#253c33')
 })
}

const labData=[
 ['prism','万晶圣殿','晶体化学',-19,112,0,0x6ae1f4,'晶种','一枚透明晶体里，校园的灯全亮着。研究员写道，“别再让它长大了。它已经学会了拼出我们的形状。”'],
 ['amber','活化反应室','有机化学',19,112,0,0xe99952,'树脂标本','有机样品里封着一只飞蛾。每次熄灯，它都把翅膀合拢一点。'],
 ['clock','错时观测所','物理',50,97,0,0x8b96ff,'不同时的钟','两座钟都准确无误。一座报出你的来时，另一座还在等你出生。'],
 ['ward','永眠病院','临床与外科',-75,77,-1.570796,0x9ed6bd,'交班簿','“把东窗留一条缝。病人们虽然不会再醒，仍然喜欢听雨。”'],
 ['vow','疫病圣所','病理与免疫',-94,54,-1.570796,0x9cc684,'第七张床','床号被反复擦洗，边角早已褪色。枕头下压着一张出院单，日期写的是明天。'],
 ['birth','万形育房','遗传与发育',-111,10,-1.570796,0xb8d56a,'玻璃温室','我们原本只打算养一株植物。如今一株植物正在照料整栋楼。'],
 ['mycel','菌丝神庭','共生微生物',-111,-13,-1.570796,0xdb7a7a,'共生信笺','厚厚的菌褶下面，墨迹还在渗出来。它们拼成的第一句话，是实验室每个清晨的问候。'],
 ['proof','无穷回廊','数学',-103,-36,-1.570796,0xdacfb3,'勘误启事','这里所有的楼梯都通向上一层。若你下了楼，请尽快联系我们。'],
 ['astral','群星遗台','天文',41,-118,1.570796,0xffce81,'手绘星图','正北方多了一颗小星。有人在旁边用铅笔写，“那是宿舍楼上忘了关的灯”。'],
 ['signal','电路墓场','电子与信息',111,-46,1.570796,0x52ebcd,'零号信号','读写记录只有一串固定的问句。每次收到应答，它就更换一个地址，继续寻找尚未归来的人。'],
 ['gear','永动机城','机械与机器人',111,36,1.570796,0xf2904b,'值班牌','从明日起，值班人员可以自行选择是否继续工作。落款是一串机器序号。'],
 ['alloy','金属之庭','材料与微纳',98,59,1.570796,0xb59671,'最后一片薄膜','从侧面看，薄膜之间有一条窄窄的小路。光走到尽头，变成了一扇窗。']
];

function lineDist(x,z,a,b){
 const dx=b.x-a.x,dz=b.z-a.z,t=clamp(((x-a.x)*dx+(z-a.z)*dz)/(dx*dx+dz*dz||1));
 return hypot(x-a.x-dx*t,z-a.z-dz*t)
}
function brokenPane(x,y,z,w,h,damage){
 near(148,()=>{
  box(x,y+h*.5,z,w,h,.084,0x101519,'raw');
  for(let s of [-1,1]){
   box(x+w*.5*s,y+h*.5,z+.08,.076,h+.22,.15,0x645c52,'metal');
   box(x,y+h*(.5+s*.5),z+.08,w+.14,.09,.15,INK,'metal');
   if(damage&&choose(.5))rod([x+s*w*.5,y+h,z+.18],[x+s*w*.37,y+h*.3,z+.61],.037,0x736253)
  }
  for(let j=0;j<11;j++){
   let u=rd(-.48,.48)*w,Y=choose(.4)?y:y+h;
   const down=Y===y?1:-1;
   let p=[xyz(x+u,Y,z+.09),xyz(x+u+rd(.01,.21),Y+down*rd(.11,.79),z+rd(.13,.29)),xyz(x+u+.29,Y,z+.08)];
   let v=p.flatMap(t=>t.toArray());
   const k='glass'+floor(originX/100)+'_'+floor(originZ/100);
   if(!sweepBatches.has(k))sweepBatches.set(k,{verts:[],inds:[],kind:'glass',color:0x708289,group:target});
   let b=sweepBatches.get(k),n=b.verts.length/3;b.verts.push(...v);b.inds.push(n,n+1,n+2)
  }
 })
}

// Yungu buildings based on the public master plan. All interiors are fictional.
function shuttleFins(){
 const rAt=y=>1.3+5.29*pow(max(0,sin(PI*clamp(y/110))),.63);
 for(let side of [-1,1]){
  const sections=48,slices=16;
  function v(t,s,bias=0){
   let u=clamp(t),a=PI*s,y=u*(side===-1?108:103.5);
   let r=rAt(y)*pow(clamp((1-u)*13),.53)+.16+bias;
   return [side*(sin(a)*r+.24)-1.75*side*u*u,y,-2+cos(a)*r*.69+side*(.62-.64*u)]
  }
  for(let k=0;k<slices;k++){
   const pts=[],ids=[];
   for(let j=0;j<=sections;j++){
    let t=j/sections;pts.push(...xyz(...v(t,k/slices)).toArray(),...xyz(...v(t,(k+1)/slices)).toArray());
    if(j){let a=j*2;ids.push(a-2,a-1,a,a-1,a+1,a)}
    if(k%2===0&&j>0)line(v(t-1/sections,k/slices,.11),v(t,k/slices,.11),.077,.095,0x8e887a)
   }
   solid(polygonGeo(pts,ids),k===0||k===15?0x232536:k===3||k===12?0x9da5a3:side===1?0xe1d5c4:0xaab4bc,'metal')
  }
  for(let j=0;j<sections;j++){
   let p=v(j/sections,.014,.29),q=v((j+1)/sections,.014,.29);
   rod(p,q,.083,0xffd98b,'lit',1,6)
  }
 }
 for(let y of [30,54,84]){
  let r=rAt(y);
  ring(0,y+2.24,-1,r,.041,0x8a7256,'metal');
  for(let j=0;j<28;j++){
   const a=j/28*TAU;
   box(r*sin(a),y+1.12,-1+r*cos(a),.07,2.23,.09,BRASS,'metal',a)
  }
 }
 // Light floats above the tip, and the two leaves drift out of alignment.
 for(let j=0;j<11;j++){
  let a=j*2.4,r=1.7+1.66*cos(j*.6);
  crystal(r*sin(a),106+j*.56,r*cos(a)-1,rd(.7,2.2),.18,0xffbe7b,a,.54)
 }
}



// ---- 02-register.js ----
// Metric datum at the centre of E10. HENN master drawing 1920 x 1357.
// Registration uses the overlapping curves and end walls on the dimensioned
// faculty image. Do not use CSS display width as a physical measurement.
// The two published drawings have different canvas padding. The trace of
// the main loop at the banks is 2164.8 px. The calibrated centreline
// is 2153.8 px for the university's 1950 m; see carveRiver().
// Its 334 px academic diameter independently agrees with 842 * 50/139 m.
const sheetUnit=1950/2153.8;
const SX=x=>(x-697)*sheetUnit,SZ=z=>(z-687)*sheetUnit,plan=(x,z)=>[SX(x),SZ(z)];
const MX=x=>(x-906)*50/139,MZ=z=>(z-512)*50/139;
const gateZ=SZ(1214),gateX=SX(693),towerX=SX(657),towerZ=SZ(441);
const TREE=V(SX(1052),0,SZ(265)),ENTRY=V(SX(1256),.083,SZ(406));
const schools=['工学院','理学院','生命科学学院','基础医学楼'];
const academicColors=[0x477597,0xaa4333,0xc2783f,0xb29550];
const buildings=[],estate=new Map(),lifts=new Map(),hatches=[],cuts=[],skywalks=[];
const portico=1.55,stairX=-2.16,carX=1.94,carZ=-3.34,stairZ=-1.46;
function globalAt(b,x,z,y=0){return V(b.x+x*b.ca+z*b.sa,y,b.z-x*b.sa+z*b.ca)}
function localAt(b,x,z){let X=x-b.x,Z=z-b.z;return {x:X*b.ca-Z*b.sa,z:X*b.sa+Z*b.ca}}
function onPlan(b,fn,y=0){frame(b.x,b.z,b.a,fn,y)}
function roomId(b,k,j){return b.id+'-'+String(k+1)+String(j+1).padStart(2,'0')}
function shortId(b,k){return k<0?'B1':k===b.n?'天台':(k+1)+'F'}
function floorHere(b,y){
 let n=b.basement?-1:0;
 for(let k=0;k<=b.n;k++)if(y>=b.y[k]-.26)n=k;
 return n
}
function boundsB(b,x,z,expand=0){
 const q=localAt(b,x,z),X=abs(q.x);
 if(b.oval)return (q.x/(b.w*.5+expand))**2+(q.z/(b.d*.5+expand))**2<=1;
 if(X<=b.w*.5+expand&&abs(q.z)<=b.d*.5+expand)return true;
 return b.wings.some(u=>abs(q.x-u.x)<=u.width/2+expand&&q.z>=b.d*.5-abs(expand)&&q.z<=b.d*.5+u.len+expand)
}
function buildingAt(p,expand=0){
 for(let b of buildings)if(p.y<b.H+2.1&&p.y>=(b.basement?-6.9:-.36)&&boundsB(b,p.x,p.z,expand))return b;
 return null
}
function register(id,name,kind,x,z,w,d,n,dy,options={}){
 const a=options.a||0,
 b={id,name,kind,x,z,a,w,d,n,dy,ca:cos(a),sa:sin(a),y:[0],suites:[],wings:[],hue:0x948678,basement:false,front:true,sideDoors:[],entryAt:0,...options};
 for(let i=0;i<n;i++)b.y[i+1]=+(b.y[i]+(i===0&&b.first?b.first:dy)).toFixed(3);
 b.y[-1]=-6;b.H=b.y[n];
 b.gate=globalAt(b,b.entryAt,d*.5+1.67,.076);
 b.hall=globalAt(b,0,0,.076);b.core=globalAt(b,carX,carZ,.076);
 b.stair=globalAt(b,stairX,stairZ,.076);
 b.travel=b.kind==='lab'?5.91:b.kind==='flat'?min(3.16,d/2-3.56):min(4.27,d/2-3.27);
 b.landing=1.54;b.cutEnd=stairZ-b.travel-b.landing;
 if(!b.envelope){
  const seq=[];for(let i=b.basement?-1:0;i<=n;i++)seq.push([b.y[i],shortId(b,i)]);
  lifts.set(id,{id,name:b.name,pos:b.core,floorList:seq,b,a:b.a});
 }
 estate.set(id,b);buildings.push(b);
 return b
}
function rectangles(b){
 let list=[[0,0,b.w,b.d]];
 for(let u of b.wings)list.push([u.x,(b.d+u.len)/2,u.width,u.len]);
 return list
}
function bays(b,each,bin='flat'){
 let half=b.w/2,C=bin==='college'?5.25:bin==='flat'?4.55:6.23;
 let H=bin==='lab'?2.24:1.5;
 let team=[];
 for(let side of [1,-1])for(let sign of [-1,1]){
  let m=sign>0?Math.ceil(each/2):floor(each/2);
  let step=(half-C-(b.kind==='lab'&&sign===-b.joinSide?7.34:0))/m;
  // Leave room around the end wall at the junction with each return.
  // A single missing bay left only .42 m between the two corner rooms.
  if(bin==='college'&&side===1){m--;step=(half-C-11.24)/m}
  for(let j=0;j<m;j++){
   const x=sign*(C+(j+.5)*step),z=side*H;
   team.push({x,z,a:side>0?0:PI,w:step,d:b.d/2-H-.23,sign,side,bin})
  }
 }
 if(bin==='college'){
  for(let wing of b.wings){
   let n=wing.suites,dz=(wing.len-.34)/n;
   for(let j=0;j<n;j++){
    const ws=wing.s;
    let x=wing.x+ws*(wing.width/2-8.68);
    team.push({x,z:b.d*.5+.17+dz*(.5+j),a:ws*PI*.5,w:dz,d:8.39,bin,wing:true})
   }
  }
 }
 team.forEach((s,i)=>{s.i=i;s.center=globalAt(b,s.x,s.z);s.depth=bin==='college'?4:bin==='flat'?2:0});
 b.suites=team;b.C=C;b.hallHalf=H
}
function makeRegistry(){
 // In the numbered campus sheet the four houses are offset, with shared
 // open spaces between H1/H2 and H3/H4. Each has its own narrower court.
 const hs=[[1136,244,1228,321,0],[1166,314,1259,391,PI],[1136,421,1228,499,0],[1166,492,1259,569,PI]];
 for(let i=0;i<4;i++){
  const [x,z,X,Z,a]=hs[i],k=collegeData[i],w=(X-x)*sheetUnit,d=20.12;
  let b=register('H'+(i+1),'H'+(i+1)+'　'+k[2]+' 书院 · '+k[4],'college',SX((x+X)/2),a?SZ(Z)-d/2:SZ(z)+d/2,w,d,7,3.56,{first:4.32,basement:true,a,index:i,hue:k[5],gem:k[7]});
  const lens=[sheetUnit*(Z-z)-d,i===1?18.9:i===3?21.6:20.1];
  for(let side of [-1,1]){
   const width=16.094;
   b.wings.push({x:side*(w-width)/2,width,len:lens[side===-1?0:1],s:side,suites:side===-1?4:2})
  }
  b.court=globalAt(b,0,32.7);k[0]=b.court.x;k[1]=b.court.z;
  bays(b,8,'college')
 }
 const C=[[445,1092,78,17],[454,1167,79,18],[383,1221,54,16],[290,1205,72,16],[299,1064,65,19],[215,1225,60,18],[218,1163,68,18],[219,1086,68,18],[226,1005,69,18],[219,926,68,18],[306,978,56,18],[381,968,55,18],[378,900,56,18],[314,855,55,18],[221,845,56,18]];
 const F=[[304,499,79,18],[301,573,65,18],[218,577,58,18],[206,506,58,18],[205,436,58,18],[361,537,36,21],[390,482,36,21],[426,431,36,21],[203,365,56,19],[282,404,56,19],[361,404,57,19],[203,288,56,19],[260,326,55,19],[318,287,55,19],[375,325,55,19]];
 for(let group of ['F','C']){
  let units=group==='C'?C:F;
  units.forEach(([x,z,w,d],i)=>{
   const id=group+(i+1);
   let name=group==='C'?(i<5?'教师周转公寓':i<10?'博士后公寓':'研究生公寓'):(i<5?'教师周转公寓':i<8?'博士后公寓':i>10?'研究生公寓':'教师周转公寓');
   let b=register(id,id+'　'+name,'flat',SX(x),SZ(z),max(33,w*sheetUnit),max(15.37,d*sheetUnit),15,3.24,{first:3.97,index:i,hue:[0x98745a,0xad9980,0x737a7a,0x778a85][(i+(group==='C'?1:0))%4]});
   bays(b,6)
  })
 }
 // Academic blocks, survey coordinates from HENN ground, upper and top plans.
 // [left, top, right, bottom, lab bays per side, rotation].
 const bars=[
 [1290,636,1500,730,10,0],[1176,791,1500,879,10,0],[1122,958,1439,1050,10,0],
 [944,920,1038,1193,15,-PI/2],[745,914,836,1193,15,PI/2],
 [374,866,653,961,15,0],[313,708,573,814,15,0],
 [189,510,491,608,15,0],[246,367,503,458,15,0]];
 bars.forEach(([x,z,X,Z,rows,a],i)=>{
  const id='E'+(i+1),school=i<3?0:i<5?1:i<7?2:3;
  let w=(a?Z-z:X-x)*50/139,d=(a?X-x:Z-z)*50/139;
  const b=register(id,id+'　'+schools[school],'lab',MX((x+X)/2),MZ((z+Z)/2),w,d,4,5.2,{a,school,first:7.2,hue:academicColors[school],idx:i,joinSide:[-1,-1,-1,-1,1,1,1,1,1][i]});
  bays(b,rows,'lab')
 });
 // Building codes outside the academic core are from the supplied wayfinding map.
 for(let [id,name,tag,x,z,w,d,n,dy,basement] of [
  ['A1','行政楼','atrium',584,1106,51,61,4,5.02],['A2','师生服务中心','atrium',802,1106,51,61,4,5.02],
  ['A3W','学术交流中心 · 西厅','atriumWing',853,1183,52,60,2,5.07],
  ['C16','师生活动中心','club',375,1077,28,60,2,5.2],
  ['C17','云谷食堂','food',509,1025,52,51,2,6.05],
  ['C18','水岸食堂','food',446,984,43,42,2,6.05],
  ['C19','风味食堂','food',306,1126,73,30,1,5.4,true],
  ['C20','生活服务站','service',365,1163,21,16,1,4.05],
  ['F18','西北生活服务站','service',157,590,14,38,2,4.14],['F19','西北驿站','service',160,325,13,17,1,4.21],
  ['F16','教师之家','club',306,452,58,26,1,5.1],
  ['F17','西北食堂','food',455,359,69,49,2,5.28],
  ['H5','书院食堂','food',1062,370,88,56,3,5.06,true],
  ['H6','实验实训楼','exam',967,219,85,32,5,4.8,true],
  ['E11','实验动物中心','research',475,572,62,33,3,7.25,true],
  ['E12','图书中心','library',588,461,93,84,7,5.2,true],
  ['E13','教学中心','teaching',810,452,112,26,5,5.22],
  ['E14','科研中心','research',946,612,92,38,4,5.2],
  ['J1','综合体育馆','gym',1182,744,138,86,2,9.6],['J2','田径场附属楼','locker',1144,1030,84,16,2,3.51],
  ['G1','通识教育中心','teaching',469,170,41,45,3,4.56],
  ['G2','后勤综合楼','service',386,156,56,72,5,4.2],['G3','实验中心','research',300,152,36,42,2,4.8],['G4','周转用房','service',200,157,47,66,2,4.2]
 ]){
  // A1 has an east entrance. Its local +Z is east and the original 51 by 61 plan is unchanged.
  const east=id==='A1';
  let b=register(id,id+'　'+name,tag,SX(x),SZ(z),(east?d:w)*sheetUnit,(east?w:d)*sheetUnit,n,dy,{a:east?PI/2:id==='F17'?PI:0,basement:!!basement,hue:tag==='food'?0x935135:tag==='gym'?0x557282:0x988364});
  if(['teaching','research','exam'].includes(tag))bays(b,max(4,floor((b.w-12)/6.1)),'lab')
 }
 // 75.70 m structural roof plus a 4.30 m crown. The adjacent lower west
 // forum is its own accessible hall. A3 is an ellipse in plan.
 register('A3','A3　学术交流中心','forum',SX(911),SZ(1179),31.5,44.3,17,4.36,{a:.452,first:5.94,oval:true,hue:0xa0855f});
 // Plans show offset wings around the teaching and research courtyards.
 const wing=(id,x,z,X,Z,n,dy,name,kind='public')=>{
  let b=register(id,name,kind,SX((x+X)/2),SZ((z+Z)/2),(X-x)*sheetUnit,(Z-z)*sheetUnit,n,dy,{a:id==='H5W'?PI:0,hue:0x8b816a});
  if(kind==='teaching'||kind==='research')bays(b,max(3,floor((b.w-12)/6)),'lab')
 };
 wing('E13W',732,416,752,505,5,5.22,'E13　教学中心 · 西翼');
 wing('E13S',778,485,826,520,5,5.22,'E13　教学中心 · 南翼','teaching');
 wing('E14N',881,541,964,564,4,5.2,'E14　科研中心 · 北翼','research');
 wing('H6S',923,280,1010,303,5,4.8,'H6　实验实训楼 · 南翼','research');
 wing('H5W',1017,328,1069,341,3,5.06,'H5　学生活动中心');
 wing('F17W',419,384,468,398,2,5.28,'F17　西北食堂 · 茶室');
 // Ancillary structures on the numbered map's unlabelled north and
 // south-east edges. Only descriptive names on the chart, no new official IDs.
 wing('N-W',600,226,643,270,2,4.98,'北园西厅','gallery');
 wing('N-E',743,226,787,270,2,4.98,'北园东厅','gallery');
 wing('N-NW',604,150,654,176,2,4.55,'北园西廊','club');
 wing('N-NE',743,150,802,176,2,4.55,'北园东廊','club');
 wing('N-R',822,168,881,194,3,4.55,'北园研习楼','teaching');
 wing('SE-W',1100,1119,1134,1167,3,4.3,'东南庭院 · 西楼','club');
 wing('SE-N',1141,1119,1187,1141,2,4.3,'东南庭院 · 北楼','club');
 wing('SE-E',1194,1110,1253,1127,3,4.3,'东南庭院 · 东楼','club');
 wing('SE-S',1197,1151,1252,1173,3,4.3,'东南庭院 · 南楼','club');
 wing('SE-A',1195,1191,1252,1209,2,4.3,'东南庭院 · 活动室','club');
 wing('SE-B',1101,1182,1134,1200,2,4.3,'东南庭院 · 艺术室','club');
 // Observation decks have individually measured elevations.
 const tower=register('ET','图书中心 · 观景塔','spire',towerX-carX,towerZ+4.17-carZ,12.52,10.8,3,30);
 tower.y=[0,30,54,84];tower.H=84;tower.gate=globalAt(tower,carX,carZ+3.35,.076);
 lifts.get('ET').floorList=tower.y.map((q,i)=>[q,i?q+' m　观景层':'地面']);
 const prof=[[209,671],[278,674],[307,675],[198,704],[244,720],[199,737],[275,746],[319,733],[222,770],[264,782],[308,777]];
 for(let j=0;j<prof.length;j++)for(let k=0;k<2&&j*2+k<20;k++){
  let [x,z]=prof[j];
  const id='D'+String(j*2+k+1).padStart(2,'0');
  let b=register(id,id+'　教授公寓','villa',SX(x+(k?7:-7)),SZ(z+k*3),12.57,15.39,3,3.53,{hue:0x886a4a,duplex:k})
 }
}



// ---- 03-grade.js ----
// A horizontal road is an authored floor, even when it straddles a cut bank.
// Keep one master record for polygon clipping, terrain tie-in and walking.
const grades=[],gradeGrid=new Map(),pavedMeshes=[];
let roadsLaid=false;
function gradeKey(x,z){return floor(x/8)*4096+floor(z/8)}
function surveyGrade(x,z,w,d,c,m,a,y){
 const p={...rect(x,z,w,d,a),c,m,y:y+groundY,id:grades.length};
 const dx=abs(p.ca)*p.w+abs(p.sa)*p.d,dz=abs(p.ca)*p.d+abs(p.sa)*p.w;
 p.left=p.x-dx;p.right=p.x+dx;p.top=p.z-dz;p.end=p.z+dz;
 grades.push(p);
 for(let i=floor((p.left-.32)/8);i<=floor((p.right+.32)/8);i++)
 for(let j=floor((p.top-.32)/8);j<=floor((p.end+.32)/8);j++){
  let k=i*4096+j,list=gradeGrid.get(k);if(!list)gradeGrid.set(k,list=[]);list.push(p)
 }
}
function gradeAt(x,z,margin=.052){
 let best=-Infinity,list=gradeGrid.get(gradeKey(x,z));
 if(list)for(let a of list)if(a.y>best&&includes(a,x,z,margin))best=a.y;
 return best
}
function gradeLoop(p){
 return [[-1,-1],[-1,1],[1,1],[1,-1]].map(([i,j])=>[p.x+p.ca*p.w*i+p.sa*p.d*j,p.z-p.sa*p.w*i+p.ca*p.d*j])
}
// Subtract a convex quadrilateral from one convex patch. Every emitted piece
// lies outside a different clipping half plane, so no two patches overlap.
function subtractGrade(poly,p){
 let clips=[],remainder=poly;
 for(let [a,b,c] of [[p.ca,-p.sa,p.w],[-p.ca,p.sa,p.w],[p.sa,p.ca,p.d],[-p.sa,-p.ca,p.d]]){
  if(remainder.length<3)break;
  let inside=[],outside=[];
  const side=q=>(q[0]-p.x)*a+(q[1]-p.z)*b-c;
  let v=remainder.at(-1),fv=side(v);
  for(let u of remainder){
   let fu=side(u);
   if((fv>0)!==(fu>0)){
    let t=fv/(fv-fu),pt=[mix(v[0],u[0],t),mix(v[1],u[1],t)];
    inside.push(pt);outside.push(pt)
   }
   if(fu>0)outside.push(u);else inside.push(u);
   v=u;fv=fu
  }
  if(inside.length===0)return [poly];
  if(outside.length>2)clips.push(outside);
  remainder=inside
 }
 return clips
}
function layRoads(){
 const surfaces=new Map();
 for(let q of grades){
  let tiles=[gradeLoop(q)];
  for(let p of grades){
   if(p===q||p.y<q.y||p.y===q.y&&p.id<q.id||p.left>=q.right||p.right<=q.left||p.top>=q.end||p.end<=q.top)continue;
   tiles=tiles.flatMap(a=>subtractGrade(a,p));
   if(!tiles.length)break
  }
  const key=q.m+'/'+q.c;
  let s=surfaces.get(key);if(!s)surfaces.set(key,s={v:[],ix:[],c:q.c,m:q.m});
  for(let poly of tiles){
   let base=s.v.length/3;
   for(let [x,z] of poly)s.v.push(x,q.y,z);
   for(let t=2;t<poly.length;t++){
    let [x,z]=poly[0],[a,b]=poly[t-1],[i,j]=poly[t];
    if((b-z)*(i-x)-(a-x)*(j-z)>1e-7)s.ix.push(base,base+t-1,base+t)
   }
  }
  // Grade the bank back into the road shoulders before triangulation.
  for(let j=floor(q.top-3);j<=q.end+3;j++)for(let i=floor(q.left-3);i<=q.right+3;i++){
   let u=abs((i-q.x)*q.ca-(j-q.z)*q.sa)-q.w,v=abs((i-q.x)*q.sa+(j-q.z)*q.ca)-q.d;
   let k=(j+hydroHalf)*hydroSize+i+hydroHalf;
   hydro[k]=max(hydro[k],2.67-hypot(max(0,u),max(0,v)))
  }
 }
 for(let {v,ix,c,m} of surfaces.values())if(ix.length){
  let o=solid(polygonGeo(v,ix),c,m);o.name='铺装 · '+m;pavedMeshes.push(o)
 }
 roadsLaid=true
}
const groundTiles=new Map();
// Use the actual diagonal of the rendered triangle, including the last two
// metres of the bank, instead of evaluating the smooth curve a second time.
function groundAt(x,z){
 const i=floor(x/68),k=floor(z/68),t=groundTiles.get(i*1024+k);
 if(!t)return landHeight(x,z);
 const {v,n}=t;
 const a=clamp((x/68-i)*n,0,n-.000001),b=clamp((z/68-k)*n,0,n-.000001);
 const u=a-floor(a),w=b-floor(b),r=3*(floor(b)*(n+1)+floor(a))+1,off=3*(n+1);
 const A=v[r],B=v[r+3],C=v[r+off],D=v[r+off+3];
 if(min(A,B,C,D)<-4)return landHeight(x,z);
 return u>w?A*(1-u)+B*(u-w)+D*w:A*(1-w)+C*(w-u)+D*u
}


// ---- 03-hydrology.js ----
// Authoring splines use [sheet x, sheet y, bank-to-bank width in metres].
// The same sampled shoreline drives both collision heights and the map.
const waterways=[],waterSegments=[],hydroSize=1241,hydroHalf=620;
const hydro=new Float32Array(hydroSize**2).fill(55);
function traceRiver(coords,closed=false){
 let path=new T.CatmullRomCurve3(coords.map(([x,z,w])=>V(SX(x),w/2,SZ(z))),closed,'centripetal');
 let n=ceilN(path.getLength()/2.35),p=path.getPoints(n);
 waterways.push(p);
 for(let j=0;j<n;j++){
  let a=p[j],b=p[j+1],u=b.x-a.x,v=b.z-a.z,d2=u*u+v*v;
  waterSegments.push([a,b]);
  let r=ceilN(max(a.y,b.y)+6);
  for(let z=max(-610,floor(a.z-r));z<min(611,b.z+r+2);z++)for(let x=max(-610,floor(a.x-r));x<min(611,b.x+r+2);x++){
   let t=clamp(((x-a.x)*u+(z-a.z)*v)/(d2||1));
   let index=(z+hydroHalf)*hydroSize+x+hydroHalf;
   const dx=x-a.x-u*t,dz=z-a.z-v*t;
   hydro[index]=min(hydro[index],sqrt(dx*dx+dz*dz)-mix(a.y,b.y,t))
  }
 }
}
function waterField(x,z){
 if(abs(x)>608||abs(z)>608)return 39;
 const X=floor(x),Z=floor(z),i=(Z+hydroHalf)*hydroSize+X+hydroHalf;
 return mix(mix(hydro[i],hydro[i+1],x-X),mix(hydro[i+hydroSize],hydro[i+hydroSize+1],x-X),z-Z)
}
function riverBed(d){return -.021-2.65*smooth((2.25-d)/7.18)}
function landHeight(x,z){return riverBed(waterField(x,z))}
function carveRiver(){
 // Fit the bank trace to the known water-ring circumference about E10.
 // This offsets the centreline by 1.6 m on average, within its width.
 const centreScale=1950/1959.9276037457837;
 traceRiver([[534,377,13],[505,414,17],[441,462,13],[420,520,14],[394,560,16],[372,611,12],[374,681,14],[383,730,18],[384,777,21],[415,842,20],[443,907,16],[470,939,14],[534,959,29],[577,993,36],[620,1013,20],[696,1025,19],[766,1017,16],[797,999,16],[821,952,12],[880,937,14],[938,924,24],[1007,863,53],[1030,824,27],[1044,757,16],[1037,698,16],[1048,632,19],[1009,544,18],[954,493,15],[920,417,12],[860,405,17],[806,396,18],[733,367,12],[685,371,12],[592,357,14]].map(([x,z,w])=>[697+(x-697)*centreScale,687+(z-687)*centreScale,min(w,35)]),true);
 traceRiver([[102,225,21],[216,233,20],[320,229,18],[422,248,21],[492,261,46],[550,307,41],[638,322,27],[739,327,19],[818,355,24],[907,362,21],[948,382,28],[982,441,27],[1045,489,25],[1090,547,21],[1173,620,26],[1244,629,26],[1344,646,17]]);
 traceRiver([[497,256,22],[521,186,22],[575,119,14],[598,63,12]]);
 traceRiver([[482,265,17],[512,291,14],[536,330,17],[537,374,11]]);
 traceRiver([[97,814,13],[189,811,12],[287,820,14],[342,812,13],[400,810,15]]);
 traceRiver([[909,934,14],[924,961,11],[979,989,15],[1057,1034,14],[1122,1055,15],[1191,1047,14],[1249,1024,12],[1336,1010,12]]);
 // Quiet pond to the west of the two southern crossings, with a small islet.
 traceRiver([[473,939,10],[525,941,9],[595,947,12],[594,996,18]]);
 // A fountain on the processional axis.
 traceRiver([[693,1157,11.9],[693,1166,12],[693,1178,11.25]]);
 for(let b of buildings){
  for(let [x,z,w,d] of rectangles(b)){
   let p=globalAt(b,x,z);
   const X=b.ca===1||abs(b.ca)>.5?w:d,D=X===w?d:w;
   for(let j=floor(p.z-D/2-4);j<=p.z+D/2+4;j++)for(let i=floor(p.x-X/2-4);i<=p.x+X/2+4;i++){
    let k=(j+hydroHalf)*hydroSize+i+hydroHalf;
    hydro[k]=max(hydro[k],min(X/2+3.6-abs(i-p.x),D/2+3.6-abs(j-p.z)))
   }
  }
 }
}
function terrain(){
 // Dense river-edge mesh among large flat parcels. Only the stairwell sites
 // with basements displace the apron under a building.
 const lowered=buildings.filter(b=>b.basement);
 function vertex(x,z){
  let y=landHeight(x,z);
  for(let b of lowered){
   if(abs(b.x-x)>b.w*.5||abs(b.z-z)>b.d*.5)continue;
   const q=localAt(b,x,z);
   if(q.z<-.11&&q.z>b.cutEnd-1.36&&q.x>stairX-3.36&&q.x<carX+3.21)return -6.39
  }
  return y
 }
 const parcels=new Map();
 for(let i=-9;i<9;i++)for(let k=-9;k<9;k++){
  const cx=(i+.5)*68,cz=(k+.5)*68;
  let fine=lowered.some(b=>abs(b.x-cx)<52&&abs(b.z-cz)<52);
  let count=fine?68:waterSegments.some(([p])=>abs(p.x-cx)<72&&abs(p.z-cz)<72)?40:2;
  const v=[],ix=[];
  for(let z=0;z<=count;z++)for(let x=0;x<=count;x++){
   let X=68*(i+x/count),Z=68*(k+z/count),j=z*(count+1)+x;
   v.push(X,vertex(X,Z),Z);
  }
  // Consolidate only perfectly horizontal regions. Keep the original vertices
  // and original diagonal everywhere the land slopes down to water or stairs.
  const step=count===68?4:count===40?4:2,n=count+1;
  for(let z=0;z<count;z+=step)for(let x=0;x<count;x+=step){
   let start=z*n+x,top=v[start*3+1],even=true;
   for(let j=0;even&&j<=step;j++)for(let l=0;l<=step;l++){
    if(v[(start+j*n+l)*3+1]!==top){even=false;break}
   }
   let stride=even?step:1;
   for(let j=0;j<step;j+=stride)for(let l=0;l<step;l+=stride){
    const a=start+n*j+l,b=a+stride,c=a+n*stride,d=c+stride;
    ix.push(a,c,d,a,d,b)
   }
  }
  // Retain the same terrain samples for footsteps, combine only the draw buffers.
  groundTiles.set(i*1024+k,{v:new Float32Array(v),n:count});
  const key=floor(i/3)*256+floor(k/3);
  if(!parcels.has(key))parcels.set(key,{v:[],ix:[]});
  const parcel=parcels.get(key),base=parcel.v.length/3;
  parcel.v.push(...v);
  for(const j of ix)parcel.ix.push(base+j)
 }
 for(const p of parcels.values()){
  const o=solid(polygonGeo(p.v,p.ix),0x767854,'grass');o.userData.terrain=1
 }
 const field=new T.DataTexture(Uint8Array.from(hydro,d=>round(255*clamp((2.6-d)*.45))),hydroSize,hydroSize,T.RedFormat);
 field.minFilter=field.magFilter=T.LinearFilter;field.needsUpdate=true;uni('waterMask',field);
 const mesh=new T.PlaneGeometry(1250,1250);mesh.rotateX(-PI/2);
 waterMesh=new T.Mesh(mesh,new T.ShaderMaterial({vertexShader:waterVS,fragmentShader:waterFS,uniforms:U,side:T.DoubleSide}));waterMesh.position.y=-.623;scene.add(waterMesh);
}
function bridgeAt(x,z,r=0){return bridges.find(b=>includes(b,x,z,r))}
function bridgeH(b,t){let u=clamp(abs(t)/b.d);return .074+b.rise*(1-u*u)**2}
function spanBridge(ax,az,bx,bz,w,name,style=0){
 let x=SX(ax),z=SZ(az),X=SX(bx),Z=SZ(bz),len=hypot(X-x,Z-z),a=atan2(X-x,Z-z);
 let bridge={...rect((x+X)*.5,(z+Z)*.5,w,len,a),name,rise:style===2?2.27:style===1?.64:1.31,id:'B'+(bridges.length+1),n:bridges.length+1};
 bridges.push(bridge);
 frame(bridge.x,bridge.z,a,()=>{
  const count=ceilN(len/1.76),road=style===1,wood=style===2;
  const color=wood?0x895841:road?0x9b9992:0x938879;
  function at(t){return bridgeH(bridge,t)}
  for(let j=0;j<count;j++){
   let v=(j/count-.5)*len,p=((j+1)/count-.5)*len,u=at(v),U=at(p);
   line([0,u-.197,v],[0,U-.197,p],w,.386,color,wood?'wood':'tile');
   for(let s of [-1,1]){
    let k=s*(w/2-.121);
    line([k,u-.211,v],[k,U-.211,p],.32,.572,wood?0x533727:0x807973,'stone');
    let open=(j>=floor(.43*count)&&j<floor(.43*count)+2)&&style!==1;
    if(open)continue;
    line([k,u+.496,v],[k,U+.496,p],.063,.077,0x77695a);
    line([k,u+1.02,v],[k,U+1.02,p],.097,.081,wood?0xa06a3a:0xb09d7d);
    if(j%2===0)line([k,u+.932,v],[k,U+.932,p],.045,.027,0xffc679,'lit');
    const b=block(k,(v+p)/2,.16,p-v,min(u,U),max(u,U)+.915,0,'rail');b.jumpable=true;
    box(k,u+.509,v,.105,1.023,.104,0x454a4a,'metal');
    near(95,()=>{for(let h=1;h<4;h++)box(k,mix(u,U,h*.25)+.482,mix(v,p,h*.25),.037,.91,.043,0x554f4b,'metal')});
    if(j%7===3){cyl(k,u+1.25,v,.124,.41,GOLD,'lit',8);glow(k,u+1.32,v,2.43,0xfbb867,.34)}
   }
   if(j%5===2)for(let s of [-1,1])cyl(s*w*.334,u/2-1.59,v,.395,u+3.1,0xb2aca2,'stone',12,1.39)
  }
  for(let s of [-1,1])for(let f of [-1,1]){
   lamp((w*.5+.78)*s,f*(len*.5+.92),3.45,wood?0xf29e5d:0xfbd9a6);
   tuft((w*.5+1.35)*s,f*(len*.5+1.25),1.19);
   if(f===1)scatterField((w*.5-.94)*s,len*.5+1,2.6,2.54,36)
  }
 });
 return bridge
}
function builtCrossings(){
 // Each crossing has its own surveyed alignment. North and east paths cross
 // both branches. Service crossings on the side brooks are independent.
 for(let args of [
  [623,967,623,1069,11.1,'南广场西桥',1],[764,964,764,1069,11.1,'南广场东桥',1],
  [366,820,460,820,7.6,'西南连桥',0],[311,622,433,622,7.6,'西门桥',1],
  [367,510,468,510,5.8,'公寓步桥',2],[430,408,540,408,5.8,'食堂桥',0],
  [693,274,693,417,19,'北轴桥',1],[897,310,897,450,6.2,'教学中心北桥',0],
  [899,474,1091,474,8.3,'书院长桥',1],[973,662,1091,666,7.1,'会堂东桥',0],
  [944,898,904,959,6.6,'运动场西桥',0],[915,984,953,954,6.2,'东南连桥',2],
  [417,178,417,309,5.1,'后勤支桥',0],[1118,510,1118,695,6.6,'书院南桥',1],
  [345,767,345,852,5.3,'西侧支桥',0],[1047,1051,1047,1013,6.34,'球场南桥',0]
 ])spanBridge(...args)
}
function riverPlanting(){
 for(let pts of waterways){
  for(let j=3;j<pts.length-4;j+=3){
   const p=pts[j],v=pts[j+1].clone().sub(pts[j-1]);v.y=0;v.normalize();
   for(let sign of [-1,1]){
    let dx=v.z*sign,dz=-v.x*sign;
    let d=p.y+rd(-.58,1.1),x=p.x+dx*d,z=p.z+dz*d;
    if(bridgeAt(x,z,2.1)||buildingAt({x,z,y:0},4))continue;
    let y=landHeight(x,z);
    if(y<-1.36)continue;
    tuft(x,z,rd(.6,1.5),pick([0xa48c52,0x59683a,0x686c41]),true,y);
    if(choose(.28))near(132,()=>rock(x,z,rd(.44,1.42),y));
    if(choose(.38))bush(x+dx*2,z+dz*2,rd(.82,2.6),0x546646,y+.157);
    if(choose(.24)){
     let X=x+dx*4.1,Z=z+dz*4.1;
     if(!buildingAt({x:X,z:Z,y:0},4.1)&&!onRoad(X,Z,2.55)&&waterField(X,Z)>1.1)tree(X,Z,rd(6.6,14.5),pick(foliageColors))
    }
   }
  }
 }
}
function onRoad(x,z,gap=1){return paths.some(a=>a.area===surface&&lineDist(x,z,a.a,a.b)<a.w/2+gap)}
function ringRadius(x,z){return hypot(x,z)/303}



// ---- 04-stair.js ----
// Walkable continuous cores. World Y is never swapped to a substitute floor.
const runways=[],links=[],flightW=1.82;
function floorPart(x,z,w,d,y,h=.242,c=0x8a8272,m='porcelain'){
 if(w<.017||d<.017)return;
 box(x,y+.034-h*.5,z,w,h,d,c,m)
}
function slabs(b,k){
 const y=b.y[k],w=b.w,d=b.d,Z=d/2,col=k<0?0x5b5b55:k===b.n?0x87857b:0xa69b87;
 const l=stairX-1.922,r=stairX+1.922;
 if(k===(b.basement?-1:0))floorPart(0,0,w,d,y,.26,col);
 else{
  floorPart((l-w*.5)/2,0,w*.5+l,d,y,.26,col);
  const cw=1.534,cd=1.537,ix=carX-cw,ax=carX+cw,iz=carZ-cd,az=carZ+cd;
  floorPart((ix+r)*.5,0,ix-r,d,y,.26,col);
  floorPart((w*.5+ax)*.5,0,w*.5-ax,d,y,.26,col);
  floorPart(carX,(iz-Z)*.5,cw*2,Z+iz,y,.26,col);
  floorPart(carX,(az+Z)*.5,cw*2,Z-az,y,.26,col);
  floorPart(stairX,(stairZ+Z)*.5,r-l,Z-stairZ,y,.26,col);
  floorPart(stairX,(b.cutEnd-Z)*.5,r-l,Z+b.cutEnd,y,.26,col)
 }
 for(let e of b.wings)floorPart(e.x,(d+e.len)*.5,e.width,e.len,y,.26,col);
 if(k<0){
  for(let s of [-1,1]){
   wall(s*(b.w/2-.16),y+2.85,0,.32,5.87,b.d,0x645c54);
   const L=b.w/2-1.96;wall(s*(1.96+L/2),y+2.85,b.d*.5,L,5.87,.27,0x675f55)
  }
  wall(0,y+2.85,-b.d*.5,b.w,5.86,.31,0x716659);
  box(0,y+4.84,b.d*.5,3.93,2.02,.31,INK,'metal');
  for(let j=0;j<3;j++)box(0,y+4.13+j*.31,b.d/2+.29,4.12,.13,.64,brassB,'metal')
 }
}
function stairCore(b){
 const low=b.basement?-1:0,half=1.92,len=b.travel,bot=stairZ,top=bot-len,depth=b.landing;
 const base=b.y[low],head=b.H+2.98,h=head-base;
 // Side walls isolate the stair from the next room and lift shaft.
 for(let s of [-1,1])wall(stairX+s*half,base+h/2,(b.cutEnd+bot)/2,.166,h,bot-b.cutEnd+.12,0x807769);
 wall(stairX,base+h/2,b.cutEnd,3.98,h,.149,0x786e61);
 box(stairX,head,(b.cutEnd+bot)/2,4.14,.29,bot-b.cutEnd+.3,0x837764);
 wall(stairX-.957,b.H+.573,bot,.0+1.88,1.07,.09,0x544739,'metal');
 for(let k=low;k<b.n;k++){
  const y=b.y[k],dy=b.y[k+1]-y,mid=y+dy/2,steps=ceilN(dy/.36);
  const padZ=top-depth/2;
  floorPart(stairX,padZ,3.82,depth,mid,.18,0x8b8271);
  const land=rect(stairX,padZ,3.83,depth+.04);land.y=mid;land.owner=b;runways.push(land);
  near(78,()=>{
   box(stairX,mid+1.61,b.cutEnd+.144,2.76,.065,.072,0xe2b677,'lit');
   for(let j of [-1,1])box(stairX+1.77*j,mid+.57,padZ,.06,1.1,depth,0x41433d,'metal')
  });
  for(let s of [-1,1]){
   const x=stairX+.96*s,p0=s<0?bot:top,p1=s<0?top:bot,lo=s<0?y:mid,hi=s<0?mid:y+dy;
   const stair={...rect(x,(bot+top)/2,1.92,len),z0:p0,z1:p1,lo,hi,b,x0:x,steps};
   b.flights??=[];b.flights.push(stair);
   near(114,()=>{
    line([x,lo-.126,p0],[x,hi-.126,p1],1.858,.206,0x635b52,'stone');
    for(let j=0;j<steps;j++){
     const t=(j+.5)/steps,Z=mix(p0,p1,t),Y=mix(lo,hi,(j+1)/steps);
     box(x,Y-.096,Z,1.864,.239,len/steps+.014,0xaa9a80,'stone');
     box(x,Y+.031,Z-s*(len/steps*.5-.023),1.84,.015,.042,j%4===0?0xe2af63:0x805d3f,j%4===0?'lit':'metal')
    }
    for(let side of [-1,1]){
     let X=x+.837*side;
     line([X,lo+.99,p0],[X,hi+.99,p1],.071,.076,0x9c7042,'metal');
     line([X,lo+.56,p0],[X,hi+.56,p1],.029,.043,0x443c35);
     for(let j=0;j<=steps;j+=2)box(X,mix(lo,hi,j/steps)+.50,mix(p0,p1,j/steps),.041,.98,.045,0x5b5044,'metal')
    }
   })
  }
  block(stairX,(bot+top)/2,.135,len-.22,y,y+dy);
  let y1=y+dy;
  if(k===low)block(stairX+.959,bot-.176,1.73,.13,y,y+dy-.44);
  if(k===low)near(80,()=>box(stairX+.959,y+(dy-.44)*.5,bot-.176,1.73,dy-.44,.143,0x544d41))
 }
 // The floor above the last flight has an open stair door, a sheltered cab
 // and a damaged parapet. There is no movement clamp on the roof edge.
 for(let s of [-1,1])box(stairX+s*half,b.H+2.89,bot+.747,.078,.122,2.16,BRASS,'metal');
 box(.01,b.H+3.04,-3.19,8.87,.257,7.36,0x857d6e);
 box(-.03,b.H+2.81,.005,8.19,.071,.057,GOLD,'lit')
}
function stairHeight(b,p,y){
 const u=localAt(b,p.x,p.z),dx=u.x-stairX;
 if(abs(dx)>1.92||u.z>stairZ+.015||u.z<b.cutEnd)return null;
 let ans=-Infinity;
 for(let k=b.basement?-1:0;k<b.n;k++){
  const low=b.y[k],high=b.y[k+1],half=(high+low)/2;
  if(low>y+.34||high<y-8)continue;
  let t=clamp((stairZ-u.z)/b.travel),h=dx<0?mix(low,half,t):mix(high,half,t);
  if(h<=y+.391)ans=max(ans,h)
 }
 if(y>=b.H-.36&&dx<0&&u.z>stairZ-.16)ans=b.H;
 return max(ans,b.basement?-6:0)
}
function arcadeLink(x,z,u,v,width,ys,rails=true){
 const L=hypot(u-x,v-z),a=atan2(u-x,v-z);
 for(let t=0;t<ys.length;t++){
  const y=ys[t],h=ys[t+1]?ys[t+1]-y:4.84;
  frame((x+u)*.5,(z+v)*.5,a,()=>{
   floorPart(0,0,width,L+.08,y,.418,IVORY,'stone');
   deck(0,0,width,L+.32,y);links.push({...rect(0,0,width,L),y});
   if(!t)mapShape('crossing',0,0,width,L);
   if(rails)for(let s of [-1,1]){
    const k=s*width/2;
    box(k,y+.39,0,.197,.781,L,STONE);block(k,0,.206,L,y,y+1.01,0,'rail');
    box(k,y+1.05,0,.11,.102,L,BRASS,'metal');
    for(let j=-L/2;j<L/2;j+=2.962)box(k,y+h*.51,j,.143,h,.144,0x625b50,'metal');
    if(ys.length>1)box(k,y+h-.36,0,.34,.743,L,0xc6b999)
   }
   if(t===ys.length-1)box(0,y+h,0,width+.38,.27,L,0x887f75,'metal')
  })
 }
}
function serviceCar(b){
 const id=b.id,start=b.basement?-6:0,end=b.H+3.055,h=end-start;
 // A full-height shaft, brass elevator surround, two sliding doors at each landing.
 for(let s of [-1,1]){
  wall(carX+s*1.658,start+h/2,carZ,.175,h,3.57,0x675d51);
  wall(carX+s*1.292,start+h/2,carZ+1.73,.731,h,.183,INK,'metal')
 }
 wall(carX,start+h/2,carZ-1.72,3.32,h,.18,0x493e38);
 for(let k=b.basement?-1:0;k<=b.n;k++){
  const y=b.y[k],rise=k===b.n?3.03:b.y[k+1]-y;
  const face=carZ+1.84;
  box(carX,y+(rise+2.38)*.5,face,3.29,rise-2.38,.184,0x403b39,'metal');
  near(74,()=>{
   for(let s of [-1,1]){
    box(carX+.942*s,y+1.26,face+.11,.147,2.52,.16,0x8d724b,'metal');
    box(carX+1.006*s,y+1.23,face+.21,.034,2.37,.038,0xffcb75,'lit')
   }
   box(carX,y+2.45,face+.1,2.05,.147,.163,0x936f48,'metal');
   box(carX+1.29,y+1.18,face+.126,.224,.453,.096,0x9c8350,'metal');
   for(let j of [-1,1])cyl(carX+1.29,y+1.18+j*.084,face+.19,.047,.072,j>0?MINT:GOLD,'lit',8,1,0,PI/2)
  })
 }
 const L=lifts.get(id);
 Object.assign(L,{stops:L.floorList.map(a=>a[0]),floor:0,height:0,open:1,demand:null,pos:b.core,button:globalAt(b,carX,carZ+2.6),facing:-b.a});
}
function cabTemplate(){
 const g=new T.Group();
 function panel(x,y,z,w,h,d,c,m='metal'){part(g,cube(),x,y,z,w,h,d,c,m)}
 panel(0,-.042,0,3.09,.176,3.26,0x50493f,'stone');
 panel(0,2.686,0,3.09,.148,3.26,0x423937);
 panel(0,1.318,-1.51,3.017,2.615,.121,0x251e24);
 for(let s of [-1,1]){
  panel(s*1.504,1.303,0,.09,2.634,3.12,0x3f3934);
  for(let k=0;k<7;k++){
   panel(1.413*s,1.234,-1.366+k*.44,.042,2.431,.031,0xb49265);
   panel(s*1.46,1.243,-1.147+k*.44,.011,2.48,.392,k%3?0x453733:0x653e32,'wood')
  }
  panel(1.302*s,1.039,0,.082,.072,2.89,brassA);
  panel(s*1.361,2.513,0,.079,.061,2.82,0xffe7b2,'lit');
  panel(s*1.226,1.307,1.509,.531,2.59,.09,0x463f39);
  for(let j=0;j<8;j++)for(let v of [-1,1])panel(s*1.2+v*.086,1.09+.101*j,1.44,.052,.037,.034,j%3?0xb08b4f:0xe2ba75,j%3?'metal':'lit');
  panel(s*1.245,1.32,-1.415,.043,2.43,.063,GOLD,'lit')
 }
 panel(0,.982,-1.339,2.673,.067,.084,brassA);
 for(let n of [.561,.492,.233]){
  part(g,hoop(.022,40),0,1.643,-1.433,n,n,n,n>.5?brassA:GOLD,n>.5?'metal':'lit');
  part(g,hoop(.022,40),0,.058,0,n,n,n,brassA,'metal',PI*.5)
 }
 for(let j=0;j<12;j++){
  let a=j*PI/6;
  strip(g,[.23*sin(a),1.643+.23*cos(a),-1.402],[.536*sin(a),1.643+.536*cos(a),-1.425],.014,brassA)
 }
 for(let j of [-1,1])panel(.42*j,2.594,0,.255,.034,2.567,0xffe5b6,'lit');
 mergeRigid(g);
 g.innerDoors=[];
 for(let s of [-1,1]){
  const wing=joint(g);g.innerDoors.push(wing);
  part(wing,cube(),0,1.28,1.49,.974,2.64,.058,0x564a3e,'metal');
  for(let x of [-.441,.394])part(wing,cube(),x*s,1.264,1.451,.042,2.481,.026,brassA,'metal');
  for(let j of [0,1])part(wing,cube(),0,.312+j*1.94,1.446,.716,.066,.029,0x91704d,'metal');
  const geo=G('cab-orbit'+s,()=>arcStrip(.572,.018,.027,s===1?-PI/2:PI/2,PI,38));
  part(wing,geo,-s*.462,1.35,1.438,1,1,1,0xffbb52,'lit');
  for(let n=0;n<6;n++){
   let t=PI*(n+.5)/6;
   strip(wing,[-s*(.467-.319*sin(t)),1.35+.319*cos(t),1.42],[-s*(.467-.703*sin(t)),1.35+.703*cos(t),1.419],.017,brassA)
  }
  mergeRigid(wing)
 }
 return g
}
let ride=null,cabArt=null;
// Immutable meshes, independent moving leaves. Retain no floor groups in
// the cache, otherwise every trip down the lift keeps an old floor alive.
const landingLeafTemplates=new Map();
function makeLanding(b,k,parent){
 const L=lifts.get(b.id),floor=b.y[k],g=joint(parent,0,0,0),leaves=[];
 g.position.copy(globalAt(b,carX,carZ+1.689,floor));g.rotation.y=b.a;
 for(let s of [-1,1]){
  if(landingLeafTemplates.has(s)){
   const wing=landingLeafTemplates.get(s).clone();
   g.add(wing);leaves.push(wing);continue
  }
  const wing=joint(g);
  part(wing,cube(),0,1.175,0,.937,2.35,.113,0x77716a,'metal');
  part(wing,cube(),.378*s,1.167,.071,.051,2.27,.026,brassA,'metal');
  for(let q of [-1,1])part(wing,cube(),-.41*s,1.172,q*.064,.015,2.281,.024,0xddbc71,'lit');
  for(let q of [.317,.411]){
   const geo=G('landing'+s+q,()=>arcStrip(q,.015,.026,s===1?-PI/2:PI/2,PI,32));
   part(wing,geo,-s*.45,1.2,.074,1,1,1,brassA,'metal')
  }
  mergeRigid(wing);landingLeafTemplates.set(s,wing.clone());leaves.push(wing)
 }
 const floorTag=shortId(b,k);
 floorLabel(carX,b.y[k]+2.638,carZ+1.95,.798,.248,floorTag,0,parent);
 const barrier=block(carX,carZ+1.715,1.852,.118,floor,floor+2.45);barrier.closed=true;
 return {L,leaves,barrier,floor}
}
function stepElevators(dt){
 if(ride){
  let q=ride,L=q.lift;
  q.t+=dt;
  const s=clamp(q.t/q.duration),t=smooth(s),p=player;
  p.vel.set(0,0,0);p.speed=0;p.roll=0;p.vy=0;p.ground=true;
  function next(stage,duration){q.stage=stage;q.duration=duration;q.t=0}
  switch(q.stage){
   case 'walk':
    p.pos.lerpVectors(q.from,q.threshold,t);
    p.face=approachAngle(p.face,-L.b.a,10,dt);p.speed=3.1;p.stride+=dt*6;
    if(s>=1)next('board',.74);break;
   case 'board':
    p.pos.lerpVectors(q.threshold,q.into,t);p.speed=2.96;p.stride+=dt*5.6;
    if(!q.manualLook)p.yaw=approachAngle(p.yaw,PI-L.b.a,5.7,dt);p.face=approachAngle(p.face,PI-L.b.a,7,dt);
    if(s>=1){next('seal',.78);sound('doors')}break;
   case 'seal':
    L.open=1-t;
    if(s>=1){L.open=0;next('rise',1.06+abs(q.to-q.at)/4.65);sound('motor')}break;
   case 'rise':
    // Trapezoidal velocity: short sinusoidal ease at each end.
    const u=.17,f=s<u?s*s/(2*u):s>1-u?1-u-(1-s)**2/(2*u):s-u*.5;
    p.pos.y=L.height=mix(q.at,q.to,f/(1-u));
    if(s>=1){p.pos.y=L.height=L.floor=q.to;next('unseal',.82);sound('lift')}break;
   case 'unseal':
    L.open=t;
    if(s>=1){L.open=1;ride=null;toast(L.name+'　·　'+L.floorList.find(x=>x[0]===q.to)[1]);checkRegion(true)}
  }
  p.base=p.pos.y;trackLayer();p.swim=p.wet=false
 }
 for(let L of lifts.values()){
  if(L.demand==null)continue;
  if(L.floor!==L.demand){
   L.open=max(0,L.open-dt*1.5);
   if(L.open===0){
    L.height+=clamp(L.demand-L.height,-dt*6.4,dt*6.4);
    if(abs(L.demand-L.height)<.016){L.floor=L.height=L.demand;sound('lift')}
   }
  }else{
   L.open=min(1,L.open+dt*1.41);if(L.open===1)L.demand=null
  }
 }
 updateCars()
}
function updateCars(){
 if(!cabArt){cabArt=cabTemplate();actors.add(cabArt)}
 const active=ride?.lift||closestCar(11.6);
 cabArt.visible=!!active;
 if(active){
  const c=active.b;cabArt.position.copy(globalAt(c,carX,carZ,active.height));
  cabArt.rotation.y=c.a;
  for(let i=0;i<2;i++)cabArt.innerDoors[i].position.x=(i?1:-1)*(.487+.916*active.open)
 }
 for(let slot of liveFloors.values()){
  const l=slot.landing;if(!l)continue;
  const fraction=abs(l.L.height-l.floor)<.04?l.L.open:0;
  l.barrier.closed=fraction<.87;
  for(let i=0;i<2;i++)l.leaves[i].position.x=(i?1:-1)*(.465+.91*fraction)
 }
}
function closestCar(limit=3.07){
 let p=player.pos;
 for(let b of buildings){
  if(abs(b.x-p.x)>16||abs(b.z-p.z)>19||p.y<(b.basement?-6.26:-.32)||p.y>b.H+.6)continue;
  let q=localAt(b,p.x,p.z);
  if(abs(q.x-carX)>min(1.85,limit)||q.z<carZ-1.71||q.z>carZ+1.856+limit)continue;
  if(limit>4||abs(q.x-carX)<1.48&&q.z<=carZ+3.606)return lifts.get(b.id)
 }
 return null
}
function callCar(L){
 let floor=L.stops.reduce((a,b)=>abs(b-player.pos.y)<abs(a-player.pos.y)?b:a);
 if(abs(floor-player.pos.y)>.8)return;
 if(L.demand!=null){toast('电梯正在驶来');return}
 if(L.floor!==floor||L.open<.95){L.demand=floor;toast('已呼梯　·　'+L.name);sound('lift');return}
 openPoint={type:'lift',lift:L.id,deck:floor};
 panel('lift','L I F T　 /　 '+L.id,L.name,'<p class="muted">选择楼层后进入轿厢，门闭合后启程。</p><div class="liftgrid">'+L.floorList.slice().reverse().map(([y,title])=>btn('deck:'+y,title+(y===floor?'　·':''),y===floor?'primary':'')).join('')+'</div>')
}
function changeDeck(id,to){
 const L=lifts.get(id),p=player,b=L.b;
 if(!L.stops.includes(to)||to===L.floor||L.demand!==null||L.open<.94||abs(player.pos.y-L.floor)>.8)return;
 jumpCancel();
 const inside=localAt(b,p.pos.x,p.pos.z).z<carZ+1.39;
 const threshold=globalAt(b,carX,carZ+2.52,L.floor),into=globalAt(b,carX,carZ+.096,L.floor);
 ride={stage:inside?'board':'walk',t:0,duration:inside?.57:.48,lift:L,at:L.floor,from:p.pos.clone(),threshold:inside?p.pos.clone():threshold,into,to};
 releaseInput();p.pitch=.034
}



// ---- 05-admin.js ----
// A1 faces the main court. The curved screen above the glazed offices remains
// legible from the water ring. The stone portico below it is an invented ruin.
function administrationPortal(b){
 const [iron,cap,trim,flag,gem,tone]=guild[6],ash=0x857566,black=0x312e30;
 const saved=random;random=rng(47621);
 const D=6.27;
 apronAt(b,14.96,11.23,0,6);
 // The book-matched bronze jambs stop outside the moving leaves.
 for(const s of [-1,1]){
  const x=3.09*s;
  box(x,2.25,.361,.524,4.5,.84,iron,29);
  for(let i=0;i<5;i++)box(x+i*.142*s,2.25,.843-i*.057,.074,4.45,.164,i===0?trim:cap,29);
  for(let j=0;j<3;j++){
   const a=4.472*s,z=.73+j*2.675;
   cyl(a,2.973,z,.52,5.81,black,'stone',16,.756);
   block(a,z,1.37,1.352,0,6.16);
   for(const [y,r,h] of [[.203,.91,.374],[.49,.83,.177],[.715,.685,.281],[.947,.672,.132],[1.211,.528,.285],[4.566,.418,.25],[5.172,.62,.097],[5.423,.71,.193],[5.725,.894,.394]]){
    cyl(a,y,z,r,h,y>5?cap:tone,29,8);
    cyl(a,y+h*.485,z,r*1.03,.057,trim,29,16)
   }
   for(let k=0;k<9;k++){
    let t=TAU*k/9;
    rod([a+sin(t)*.52,1.016,z+cos(t)*.52],[a+sin(t)*.398,5.139,z+cos(t)*.398],.086,cap,29,.73,7);
    quill(a+sin(t)*.43,4.36,z+cos(t)*.43,.25,1.341,.12,k%2?trim:cap,0,.306,t)
   }
   if(s===1)vaultRib(0,5.72,z,8.983,3.51,.85,ash,3);
   if(s===1)vaultRib(0,5.71,z+.394,8.67,3.28,.21,trim,3,true)
  }
  // Two niches with eroded officials, each lit from a low basin.
  for(let k=0;k<3;k++){
   const X=s*(8.74+k*6.55),Y=k===0?10.047:13.8;
   vaultRib(X,Y-4.13,3.519,6.475,4.482,.49,k===0?tone:cap,k%3);
   vaultRib(X,Y-4.117,3.829,6.21,4.121,.153,trim,k%3,true);
   for(let a of [-1,1]){
    const left=X+a*3.176;
    box(left,Y*.5,3.26,.598,Y+2.55,1.143,iron,29);
    for(let q of [-.214,.214])box(left+q,Y*.451,3.892,.084,Y*.924,.229,cap,29);
    for(let y of [.35,1.046,Y-4.13,Y*.951])box(left,y,3.472,.91,.281,1.241,cap,29);
    block(left,3.23,.714,1.337,0,8)
   }
   if(k===0){
    box(X,3.817,3.28,5.57,7.926,.462,black);
    for(let j=0;j<3;j++)box(X,.213+.414*j,4.025,4.37-j*.34,.405,2.731-j*.217,j%2?cap:ash,29);
    block(X,4.105,4.325,2.714,0,6.45);
    mourner(X,1.314,4.192,6.996,-s*.166,6);
    glow(X,1.647,5.829,5.4,0xf6a657,.806);
    for(let a of [-1,1]){
     cyl(X+1.561*a,.733,6.79,.509,1.441,iron,'metal',8,.8);
     brazier(X+1.561*a,1.599,6.79,.922,6);
     block(X+1.561*a,6.79,.967,.979,0,1.51)
    }
   }else{
    pennant(X,Y-2.443,4.081,3.794,8.617,k===1?0x5b2135:0x43303a,k+(s>0?1:2),.017*s);
    bossSeal(X,Y-3.263,4.387,.821,6,true)
   }
  }
  box(s*4.54,5.918,3.294,.982,.497,6.596,ash);
  for(let j=0;j<2;j++){
   let u=s*(4.163+j*.539);
   line([u,5.969,D+.18],[u,9.405,.37],.149,.163,cap,29);
   box(u,6.035,3.356,.151,.181,6.374,trim,29)
  }
  bronzeWing(s*1.463,7.041,D+.488,3.95,s,6,.694);
  quill(s*4.468,6.315,D+.417,.872,5.106,.357,cap,-s*.081);
  quill(s*4.468,6.284,D+.661,.368,3.827,.122,trim,-s*.091);
  for(let t of [3.43,3.62])box(s*t,.053,5.531,.049,.032,10.606,trim,29);
  for(let j=0;j<5;j++){
   box(s*3.45,.071,1.91+j*2.04,.273,.032,.272,cap,29,PI/4)
  }
 }
 // Varnished bronze fans under the soffit, cut away above the doors.
 for(let i=0;i<=24;i++){
  let x=(i-12)*.367,y=5.948+3.435*pow(max(0,1-abs(x/4.4)),.683);
  box(x,y,3.33,.389,.167,6.267,i%3===1?cap:iron,29);
  if(i%2===0)box(x,y-.111,3.22,.053,.075,6.197,trim,29)
 }
 box(0,4.471,.336,7.59,.488,1.099,iron,29);
 box(0,4.63,.97,7.751,.097,.211,trim,29);
 box(0,4.268,.934,5.73,.037,.057,0xffd490,'lit');
 for(let j=0;j<4;j++){
  vaultRib(0,5.891,D+.404-j*.154,9.015+j*.339,3.615+j*.252,.285,j%2?cap:trim,0,j===0);
  ring(0,7.397,D+.367+j*.047,1.614-.233*j,.033,j%2?trim:cap,29,0,0,0,56)
 }
 bossSeal(0,7.421,D+.543,.944,6,true);
 for(let i=0;i<29;i++){
  const a=TAU*i/29;
  quill(sin(a)*1.459,7.421+cos(a)*1.459,D+.525,.172,.28+.48*abs(cos(a*4)),.099,i%4===0?trim:cap,-a,0,0,1)
 }
 votiveWheel(0,4.469,3.27,1.205,6);
 glow(0,2.85,1.627,5.34,0xffc072,.92);
 for(let j=0;j<3;j++)ring(0,.077,7.792,2.029+.181*j,.012,j%2?iron:trim,29,PI/2,0,0,60);
 scatterField(-8,8.427,4.82,3.8,49,0);scatterField(13.26,6.476,7.61,3.51,76,0);
 random=saved
}


// ---- 05-craft.js ----
// The eclipse grew through each wall differently. These forged components
// have volumetric profiles, including the returns visible from underneath.
// Every size uses one set of local vertices so the campus can instance them.
const guild=[
 // iron, cap, inlay, cloth, glow, stone
 [0x403438,0x87623a,0xe7ae5e,0x855321,0xffb749,0x756559], // Autumn
 [0x233739,0x5b725b,0xb89c52,0x254837,0x4fe8b6,0x48514a], // Spring
 [0x43252b,0x883e36,0xe8a065,0x821e21,0xff5338,0x653b38], // Summer
 [0x263344,0x48627a,0xa0c2d2,0x233958,0x68bcff,0x424f59], // Winter
 [0x322d2c,0x61473a,0xc28d54,0x613438,0xff915a,0x64594e],
 [0x252e37,0x4b5652,0xb4a27e,0x294449,0x9ce0df,0x535353],
 [0x373031,0x6f523e,0xc5a470,0x493145,0xffc882,0x71675a],
 [0x402b2e,0x70443a,0xc99357,0x722826,0xff8746,0x705345],
 [0x332f33,0x605c58,0xb6a37e,0x3b4048,0xe8cc88,0x666257],
 [0x25313a,0x465666,0x859fad,0x34384b,0x7dccf0,0x545760]
];
function sealIndex(b){
 if(b.kind==='college')return b.index;
 if(b.kind==='flat')return b.id[0]==='C'?[4,8,6][b.index%3]:[5,9,8][b.index%3];
 if(b.kind==='lab')return [9,7,5,6][b.school];
 if(b.kind==='food')return 7;
 if(b.kind==='villa')return 4;
 if(b.kind==='library')return 0;
 if(b.kind==='teaching'||b.kind==='gym'||b.kind==='research')return 5;
 if(b.kind==='atrium'||b.kind==='forum')return 6;
 return 8
}
function carvedShape(name,bands,depths,surface,split=false){
 return G('relic-'+name,()=>{
  const p=[],q=[],uv=[];
  for(let j=0;j<=bands;j++)for(let i=0;i<=depths;i++){
   const t=j/bands,u=i/depths;
   const k=p.length/3;
   p.push(...surface(t,u,j,i));uv.push(u,t);
   if(i&&j&&!(split&&split(t,u,j,i)))q.push(k-depths-2,k-depths-1,k,k-depths-2,k,k-1)
  }
  return polygonGeo(p,q,uv)
 })
}
function relief(x,y,z,w,h,d,c,m,g,yaw=0,rx=0,rz=0){
 batch(g,xyz(x,y,z),rot(angle+yaw,rx,rz),w,h,d,c,m)
}
// A two-centred ogee and its continuous chamfer. UV u follows the moulding.
function vaultRib(x,y,z,w,h,d,c,style=0,thin=false,m=29){
 const miter=thin?.019:style===2?.083:.061;
 const g=carvedShape('vault'+style+Number(thin),style===1?10:16,7,(t,u,j,i)=>{
  const a=t*2-1,r=abs(a),s=a>=0?1:-1;
  const curve=t=>style===1?[1-t,.013+.987*t]:style===2?[1-t*t,1.44*t-.44*t*t]:
    style===3?[1-t*t,t*.76+t*t*.24]:[1-t*t*(1.3-.3*t),1.28*t-.57*t*t+.29*t*t*t];
  const [X,Y]=curve(1-r);
  const [dX,dY]=curve(1-r+.001),l=hypot(dX-X,dY-Y);
  const [off,p]=[[-1,-.63],[-1,.33],[-.69,.94],[-.49,.698],[.41,.776],[.84,.496],[1,-.57],[-1,-.63]][i];
  return [(s*(X+off*miter*(dY-Y)/l))*.5,Y-off*miter*(dX-X)/l,p*.5]
 });
 relief(x,y,z,w,h,d,c,m,g)
}
function quill(x,y,z,w,h,d,c,rz=0,rx=0,a=0,mode=0,m=29){
 const g=carvedShape('quetzal'+mode,8,6,(t,u,j,i)=>{
  let h=mode===1?(.14+.81*pow(1-t,.29)):mode===2?.06+pow(max(0,sin(t*PI)),.53)*.97:
   .032+pow(max(0,sin(t*PI)),.62)*(.91+.18*t);
  if(j===8)h=.009;
  const edge=[[-1,.08],[-.53,.14],[0,1],[.51,.17],[1,.06],[0,-.26],[-1,.08]][i];
  return [h*edge[0]*.5+(mode===2?.144:0)*sin(PI*t),t,edge[1]*h+.246*t*t]
 });
 relief(x,y,z,w,h,d,c,m,g,a,rx,rz)
}
function pennant(x,y,z,w,h,c,variant=0,tilt=0){
 // Scalloped, torn and folded field standards. Anchor along the upper edge.
 const g=carvedShape('standard'+variant,18,16,(t,u,j,i)=>{
  const v=u-.5,q=variant+1;
  const tat=.29*abs(v)+.041*sin(i*1.61*q)+.117*(.5+.48*sin(i*7.7+q*29));
  return [v+.041*sin(t*3.1+q)*t+.126*t*t*(variant%2?1:-1),
   -t+tat*pow(t,6),.052*sin(27*v+t*.72)+.038*cos(v*42-t*1.72)+.162*t*t+.049*sin(t*8.76+v*2.71)]
 },(t,u,j,i)=>j>10&&(i*71+j*19+variant*23)%61<j-9);
 relief(x,y,z,w,h,min(2.7,w),c,30,g,0,0,tilt)
}
function bossSeal(x,y,z,r,design,deep=false){
 const [iron,cap,trim,,gem]=guild[design];
 cyl(x,y,z,r,.19*r,iron,'metal',10,1,0,PI/2);
 ring(x,y,z+.104*r,r*.94,.068,cap,29,0,0,.38,24);
 ring(x,y,z+.119*r,r*.783,.029,trim,'metal',0,0,0,24);
 const n=design===2?9:design===3?6:design===1?5:7;
 for(let i=0;i<n;i++){
  let t=TAU*i/n;
  quill(x+sin(t)*.16*r,y+cos(t)*.16*r,z+.134*r,.207*r,.614*r,.11*r,i%2?cap:trim,-t,.01,0,0)
 }
 oval(x,y,z+.166*r,r*.163,r*.252,.159*r,gem,'gem',0,0,0,1);
 if(deep)for(let j=0;j<4;j++){
  const a=j*PI/2;
  quill(x+r*.79*sin(a),y+r*.79*cos(a),z+.11*r,.246*r,.646*r,.11*r,trim,-a)
 }
}
function brazier(x,y,z,r,id,pool=true){
 const [iron,cap,trim,,gem]=guild[id];
 cyl(x,y-.122*r,z,.366*r,.238*r,iron,'metal',8,1.29);
 cyl(x,y+.16*r,z,.361*r,.303*r,cap,29,8,1.71);
 cyl(x,y+.323*r,z,.649*r,.095*r,trim,29,8,.836);
 const c=id===1||id===3||id===5||id===9?gem:0xffc376;
 for(let j=0;j<5;j++){
  let a=TAU*j/5,u=.256*r*sin(a),v=.256*r*cos(a);
  quill(x+u,y+.339*r,z+v,.36*r,(.633+.32*sin(5.74*j))*r,.16*r,c,.19*sin(a),.116*cos(a),a,2,'lit')
 }
 for(let j=0;j<4;j++){
  const a=j*PI/2;
  quill(x+.481*r*sin(a),y+.334*r,z+.481*r*cos(a),.156*r,.597*r,.079*r,cap,0,.166,a,1)
 }
 if(pool)glow(x,y+.81*r,z,r*4.9,c,.47)
}


// ---- 05-diadem.js ----
// The fragments of an astronomical dial remain along the south axis.
// Broken filigree has a metallic back and is readable from both sides.
function bronzeWing(x,y,z,L,s,style,dy=0){
 const [iron,cap,trim,,gem]=guild[style];
 const rail=(t,h=0)=>[x+L*s*t,y+L*(.048*t+.077*sin(3.7*t)+.051*t*t+h)+dy*t,z+.177*sin(t*3.142)];
 for(let j=0;j<8;j++){
  const v=j/8,p=rail(v);
  rod(p,rail(v+.125),.0149*L*(1-.627*v),cap,29,.93,7);
  rod(rail(v,-.016),rail(v+.125,-.016),.0068*L,trim,29,.91,7);
  const fan=.78+.262*cos(2.21*v),q=.92+.08*sin(j*4);
  quill(...p,L*.073*q,L*(.166-v*.053),L*.028,j%3?cap:trim,-s*(fan+.04),.134,0,2);
  if(j<7){
   let f=rail(v+.064,-.029);
   quill(...f,L*.033*q,L*(.138-v*.067),L*.016,j%2?iron:cap,-s*2.233,.059,0,1);
   if(j%2===0)oval(f[0],f[1],f[2]+L*.011,L*.016,L*.021,L*.014,gem,'gem',0,0,0,1)
  }
 }
}
// The two silent registrars cast a narrow line of amber light under the eaves.
function southFrieze(){
 const mk=0xc99259,iron=0x332b2b;
 for(let s of [-1,1]){
  const id=s>0?2:3,o=s>0?0x773737:0x304658;
  box(21.28*s,5.968,4.754,3.8,9.87,.146,iron,29);
  box(21.28*s,1.313,5.31,3.15,1.071,1.706,0x473b37);
  block(21.28*s,5.35,3.22,1.728,0,2.11);
  for(let t of [1.08,1.75,1.926]){
   box(21.28*s,t,5.27,3.27,.187,1.847,t<1.4?0x5a4636:mk,29)
  }
  mourner(21.28*s,2.05,5.49,7.07,-s*.214,id);
  for(let j of [-1,1]){
   const x=21.27*s+j*2.72;
   box(x,6.13,4.874,.432,12.1,.62,iron,29);
   box(x,6.65,5.186,.135,10.45,.107,mk,29);
   for(let y of [1.061,1.41,4.751,8.914,9.034,11.967]){
    box(x,y,4.93,.671,.093,.792,mk,29)
   }
   quill(x,9.684,5.154,.69,4.669,.251,0x725532,-j*.072,.047,0,2);
   quill(x,9.459,5.391,.213,3.227,.138,0xf6b856,-j*.072,.126,0,0,'lit');
   brazier(21.28*s+j*1.357,2.049,6.13,.794,0)
  }
  vaultRib(21.28*s,7.116,5.54,5.51,4.663,.74,0x573929,2);
  vaultRib(21.28*s,7.22,5.963,5.38,4.482,.143,mk,2,true);
  bossSeal(21.28*s,11.56,5.967,.641,id,true);
  pennant(16*s,10.46,3.91,2.532,8.07,o,id,.011*s);
  rod([14.59*s,10.383,3.94],[17.48*s,10.383,3.94],.09,mk,29);
  pennant(13.86*s,10.491,4.287,1.059,4.76,0x573d3c,id+2,.053*s);
  bronzeWing(1.32*s,11.134,5.17,7.92,s,id,.412);
  bronzeWing(17.848*s,11.032,5.236,5.96,-s,6,.974);
  for(let j=0;j<4;j++){
   const x=(18-j*.107)*s;
   const d=4.439-.186*j;
   const height=2.474+j*.243,w=4.439+j*.834;
   const pt=t=>[x-w*s*(1-cos(1.571*t)),10.54-height*(1-sin(1.571*t)),d];
   for(let k=1;k<=11;k++)line(pt((k-1)/11),pt(k/11),j?.082:.244,.258,j%2?mk:iron,29)
  }
  near(131,()=>{
   for(let j=0;j<15;j++){
    let u=(j+.52)/15,t=2.284+15.431*u;
    line([s*t,10.733,4.758],[s*(t+.327),11.581+.629*sin(6.28*u),4.834],.081,.097,0x886239,29)
   }
  })
 }
 for(let y of [10.749,11.051,12.617,12.965]){
  box(0,y,4.848,48.84,.062,.213,y>12.93?0x4d3c36:mk,29)
 }
 for(let x of [-10.7,-9.8,9.8,10.7]){
  let z=4.248;
  rod([x,10.59,z],[x,8.46,z],.036,mk,29);
  bossSeal(x,8.23,z,.33,x>0?0:3);
  quill(x,7.924,z,.266,1.057,.107,0xffc470,PI,.026,0,0,'lit');
  glow(x,7.83,z,2.109,0xff9a56,.24)
 }
 // Align the dial centre with the sun as seen from the first landing.
 const cx=-.13,cy=11.527,Z=5.427;
 bossSeal(cx,cy,Z,1.667,0,true);
 ring(cx,cy,Z+.338,1.522,.017,0xffb853,'lit',0);
 for(let j=0;j<32;j++){
  let a=TAU*j/32;
  quill(cx+1.528*sin(a),cy+1.528*cos(a),Z+.331,.19,j%4?.407:.888,.113,j%2?0x81613b:mk,-a)
 }
 quill(cx,cy+.449,Z+.478,.41,2.272,.107,0xffc264,.014,.055,0,0,'lit');
 glow(cx,cy,Z+.722,5.17,0xffae57,.478)
}
function chapterLeaf(x,y,z,w,h,id,accent=false){
 const [iron,cap,trim,rag,gem]=guild[id];
 vaultRib(x,y,z,w,h,.461,iron,0);
 vaultRib(x,y+.143,z+.141,w*.977,h*.94,.363,cap,0,true);
 near(198,()=>{
  vaultRib(x,y-.071,z+.241,w*.941,h*.879,.119,trim,0,true);
  for(let s of [-1,1]){
   box(x+s*w*.497,y-.34,z-.009,.223,1.102,.483,cap,29);
   quill(x+s*w*.497,y-.316,z+.21,.238,h*.683,.124,trim,-s*.137);
   quill(x+s*w*.413,y+.429,z+.229,.353,h*.663,.146,cap,s*.438,0,0,2);
   if(accent)quill(x+s*w*.38,y+.262,z+.28,.146,h*.457,.119,gem,s*.552,.081,0,0,'gem')
  }
  const r=min(w*.16,h*.224);
  if(accent)bossSeal(x,y+h*.61,z+.24,r,id);
  else quill(x,y+h*.314,z+.211,.447,h*.491,.183,trim,.054,0,0,2)
 })
}
function archiveBay(k,w,h,exit,yaw){
 const count=max(2,round(w/6.944)),pitch=w/count,id=0;
 const [iron,cap,trim,rag]=guild[id],even=!(k%2);
 const offset=round(yaw*21);
 for(let j=0;j<count;j++){
  let x=(j+.5)*pitch-w*.5;
  const front=exit!==undefined&&abs(x-exit)<pitch*.5+1.63;
  const a=j+offset+3*k;
  if(!even&&k!==5){
   if(!front){
    box(x-pitch/2,h*.47,.489,.238,h*.94,.601,cap,29);
    quill(x-pitch/2,.63,.762,.349,h*.698,.122,trim,.035);
    if(a%5===1)pennant(x,h-.332,.774,1.396,h*.79,rag,4)
   }
  }else if(!front){
   chapterLeaf(x,h*.308,.727,pitch*.987,h*.612,id,a%3===0);
   box(x-pitch*.493,h*.46,.52,.331,h*.933,.507,iron,29);
   if(a%6===1&&k>=2)pennant(x+.12,h-.07,.987,2.037,h*.902,0x643631,5)
  }
  near(206,()=>{
   for(let s of [-1,1])quill(x+s*pitch*.41,h-.653,.731,.19,pitch*.387,.101,trim,-s*1.637,.073,0,1)
  })
 }
 if(exit!==undefined){
  let r=min(5.183,min(exit+w*.5,w*.5-exit)-.44);
  if(r>2.57){
   let g=min(3.08,h*.582);
   vaultRib(exit,g,1.437,2*r,h-g+.273,.742,iron,2);
   vaultRib(exit,g,1.791,2*r-.312,h-g+.137,.156,trim,2,true);
   bossSeal(exit,h-.397,1.96,.651,0,true);
   for(let s of [-1,1]){
    box(exit+1.79*s,1.5,.624,.237,2.987,.653,iron,29);
    box(exit+1.79*s,1.5,.978,.064,2.97,.037,trim,29);
    quill(exit+s*1.841,2.285,1.034,.691,2.576,.215,cap,-s*.776);
    if(k===0)pennant(exit+s*5.69,h-.22,.736,2.866,h*.875,0x743d2b,s+2)
   }
  }
 }
}
function dialSection(j,n,b,len){
 const H=b.H,cap=0x95724b,trim=0xe6c786,iron=0x3e3435;
 if(j%3===0){
  for(let k of [2,6,10,14]){
   let y=b.y[k],h=b.y[k+3]-y;
   for(let s of [-1,1]){
    box(s*len*1.44,y+h*.5,.612,.256,h,.772,iron,29);
    quill(s*len*1.426,y,.931,.526,h*.86,.237,cap,-s*.076);
    quill(s*len*1.44,y+h*.414,.974,.41,h*.581,.147,trim,s*.245)
   }
   vaultRib(0,y+h*.554,.91,len*2.919,h*.462,.669,cap,2);
   vaultRib(0,y+h*.522,1.065,len*2.757,h*.449,.18,trim,2,true);
   if((k===6||k===14)&&j%9===0){
    pennant(0,y+h-.221,1.214,len*1.566,h*.95,j%2?0x5c332e:0x63472c,j%5)
   }else quill(0,y+h-.103,1.081,.633,3.564,.223,trim,PI,.039,0,2)
  }
  quill(0,H-6.63,1.12,.917,10.614,.449,cap,0,.093,0,2);
  quill(0,H-3.78,1.49,.231,7.52,.093,0xffbf69,.014,.097,0,0,'lit');
  bossSeal(0,H-1.53,1.581,.731,6,true);
  if(j!==0){
   chapterLeaf(0,3.21,1.037,len*2.948,b.y[2]-3.641,6,j%6===0);
   for(let s of [-1,1])box(s*len*1.441,1.818,.858,.414,3.69,.726,iron,29);
  }
 }
 if(j===0)for(let s of [-1,1]){
  box(4.39*s,4.144,.46,.71,8.417,.93,iron,29);
  quill(4.39*s,2.513,.967,.86,7.823,.288,cap,s*.139);
  bossSeal(4.39*s,6.285,1.398,.653,6,true);
  pennant(7.51*s,10.12,-.319,2.573,8.94,0x6f2928,s+3)
 }
}



// ---- 05-emblems.js ----
function thresholdCrest(b,w,id,off){
 const [iron,cap,trim,flag,gem,tone]=guild[id],H=b.H,h=min(3.83,b.y[1]-.42),
  rise=min(H-h+.72,b.kind==='college'?6.02:4.784),r=min(4.49,w*.318),out=3.619;
 if(rise<.55)return;
 const style=id===2||id===7?2:id===1?3:id===3?1:0;
 const lift=h+rise;
 for(let j of [-1,1]){
  let x=r*j;
  if(b.kind!=='villa'){
   box(x,h/2,2.822,.461,h,.827,tone);
   box(x,h/2,3.217,.363,h,.36,iron,29);
   for(let q of [-1,1])box(x+q*.181,h/2,3.369,.069,h,.155,cap,29);
   for(let y of [.234,.66,h-.522,h-.153]){
    box(x,y,3.123,.721,.166,.928,cap,29);
    box(x,y+.102,3.242,.772,.048,.822,trim,29)
   }
   if(r>3){
    box(x,.506,3.692,.639,1.028,.671,iron);
    brazier(x,1.149,3.745,.652,id)
   }
  }
  line([x,h,out-.124],[x*.84,lift,.12],.272,.242,iron,29);
  if(rise>1.41){
   const rx=r*.763;
   quill(x,h,out,.433,rise*.779,.216,trim,.131*j);
   quill(x,h,out,.639,rise*.514,.245,cap,-.508*j);
   quill(x,h,out,.298,rise*.387,.206,trim,-.764*j);
   line([x-.12*j,h+.297,3.351],[j*.2,lift-.269,.766],.124,.143,cap,29);
   for(let i=0;i<4;i++){
    const u=1-i*.111,l=(.89-i*.147)*rise,t=rx*(1-.148*i);
    quill(j*t,h+.161,out-.324,.48*u,l,.236,cap,-(.056+i*.211)*j,-.244,0,2)
   }
  }
 }
 near(198,()=>{
  vaultRib(0,h+.039,out,2*r,rise,.689,cap,style);
  vaultRib(0,h+.029,out+.297,2*r-.517,rise*.924,.169,trim,style,true);
  vaultRib(0,h+.039,out-.578,2*r+.05,rise*.955,.419,iron,style);
  box(0,h,out+.11,2*r+.72,.173,.33,cap,29);
  box(0,h+.177,out+.09,2*r+.79,.073,.208,trim,29);
  if(rise>1.08){
   const R=min(1.219,r*.251,rise*.282);
   const y=h+rise*.421;
   bossSeal(0,y,out-.049,R,id,true);
   line([0,y+R,out],[0,lift,out],.121,.218,cap,29);
   for(let s of [-1,1]){
    line([R*.86*s,y,out],[s*r*.89,h+.221,out],.077,.087,trim,29);
    for(let n=1;n<=4;n++)quill(.63*R*s,y-.438*R,out-.11,R*.23,r*(.37+.077*n),.139,
     n%2?cap:trim,-s*(.736+.156*n),.014,0,n%2)
   }
  }
 })
}
function mourner(x,y,z,h,a,c){
 // Cowl, folded arms, faceplate and fan of trailing cloth.
 frame(x,z,a,()=>{
  let u=h/7;const [iron,cap,trim,,gem,tone]=guild[c];
  const hood=carvedShape('lament',18,27,(t,v)=>{
   const a=v*TAU;
   const w=.79-.53*sin(t*PI)+.16*sin(11*a+t*1.78)+.069*cos(17*a-t*6.21);
   const r=(.91*w+.52)*(1-.23*t);
   return [sin(a)*r,5.22*t+.316*(cos(3*a)-1)*(1-t)**5,.68*r*cos(a)+.31*t]
  });
  relief(0,0,0,u,u,u,tone,29,hood);
  oval(0,5.63*u,.29*u,.68*u,.993*u,.62*u,iron,'stone',0,.214,0,2);
  oval(0,5.82*u,.73*u,.424*u,.548*u,.33*u,cap,29,0,.131,0,2);
  quill(0,5.43*u,.976*u,.427*u,.77*u,.142*u,trim,0,.01);
  ring(0,5.666*u,.024*u,u*1.59,.036,cap,29,0,0,0,36);
  for(let j=0;j<13;j++){
   let t=(j-6)*.235,L=j%2?.53:.81;
   quill(1.39*u*sin(t),5.66*u+1.39*u*cos(t),.022*u,.18*u,L*u,.18*u,trim,-t,.018)
  }
  for(let s of [-1,1]){
   quill(s*.107*u,5.87*u,1.012*u,.071*u,.298*u,.061*u,gem,-s*1.194,0,0,0,'lit');
   rod([s*.64*u,4.88*u,.07*u],[s*1.089*u,3.42*u,.813*u],.452*u,cap,29,.722,10);
   rod([s*1.09*u,3.42*u,.813*u],[s*.225*u,4.21*u,1.488*u],.327*u,cap,29,.54,10);
   for(let i=0;i<5;i++){
    let t=i*.188;
    quill(.63*s*u,4.69*u,.03*u,(.583-t*.25)*u,(2.12-.24*i)*u,.27*u,i%2?cap:trim,-s*(.382+t),.12,0,2);
    quill(s*(.293+i*.04)*u,(4.18-.036*i)*u,1.496*u,u*.064,u*.53,u*.058,trim,s*(.411-.066*i))
   }
   for(let j=0;j<5;j++){
    const p=j*.127;
    quill(s*(1.043-p)*u,(.024+p*1.84)*u,.57*u,.413*u,(3.95-p*1.22)*u,.148*u,
     j%2?cap:iron,s*(.235-.34*p),.017,0,2)
   }
  }
  oval(0,4.472*u,1.519*u,.277*u,.432*u,.227*u,gem,'gem');
  glow(0,4.53*u,1.87*u,3.17*u,gem,.464)
 },y)
}
function seasonWall(b,w,side,opt,n,off){
 const id=b.index,[iron,cap,trim,flag,gem,tone]=guild[id],H=b.H,
  outside=opt.end||opt.back||opt.wingEnd||opt.wing&&w>28,
  count=clamp(round(w/18),1,6);
 for(let j=0;j<count;j++){
  const x=w*((j+.5)/count-.5),s=(j%2?-1:1),z=off+.75;
  if(id===1){
   // Growths climb in counter-rotating pairs. Follow the mullions across
   // the roof and across the corner, never the usable ground-floor door.
   const u=opt.front&&abs(x)<7?x+9.8:x;
   const v=clamp(u+rd(-3.1,3.51),-w*.47,w*.47),r=rd(.871,1.544);
   let axis=[[u,0,z+3.29],[u-s*1.15,2.11,z+1.532],[v+s*1.83,H*.193,z],[v+s*4.63,H*.39,z-.39],
     [v+s*3.27,H*.572,z+.21],[v-s*1.63,H*.766,z+.41],[v-s*4.01,H+1.712,z-.44],[v-s*7.91,H+1.62,-2.53]];
   snare(axis,r,0x493d2c,false,4);
   for(let q of [-1,1]){
    braid([[u,.127,z+4.2],[u+1.71*q,3.16,z+.39],[u+2.74*q,6.3,z+.34],[v+4.63*s,10,z+.29],
     [v+4.67*s+3.71*q,13.91,z],[v+4*s+7.31*q,16.76,z-1.14]],.394,0x6e5c43,'bark',.054);
   }
   for(let k=0;k<3;k++){
    const t=axis[2+k*2],l=k===2?rd(4.57,9.6):rd(2.89,6.05);
    for(let j=0;j<4;j++){
     const v=j?l*rd(.3,.76):l;
     quill(t[0]+rd(-1.3,1.3),t[1]-.42,t[2]+.036,.253*v,v,.144*v,tint(gem,.837),rd(-.54,.54),rd(.07,.4),rd(-.61,.61),0,32)
    }
    glow(t[0],t[1]+1.67,t[2]+.873,l*1.017,gem,.223)
   }
   near(160,()=>fallingGarden(v+4*s,H*.59,z,6.1,8.12,0x54653c))
  }else if(id===2){
   if((j%2===0||opt.front)&&w>16.5&&abs(x)>6.5&&!opt.end){
    const h=opt.back?10.23:8.84;
    box(x,.83,z-.21,3.74,1.68,2.21,iron);
    box(x,1.692,z-.21,3.844,.198,2.44,cap,29);
    near(198,()=>mourner(x,1.92,z,h,0,2))
   }
  }else if(id===3){
   for(let q=0;q<5;q++){
    let X=x+(q-2)*2.187,Y=H-rd(2.47,11),L=H-Y;
    quill(X,H-.17,z,rd(.43,1.06),L,.277,tint(gem,rd(.382,.734)),PI+rd(-.216,.216),-.029,.02,1,32);
    if(q%2)line([X,H,z+.05],[X,Y+.64,z+.171], .044,.049,gem,'gem')
   }
  }else{
   const l=rd(5.2,9.3);
   near(198,()=>{
    for(let s of [-1,1])for(let k=0;k<4;k++){
     let a=s*(.183+k*.152);
     quill(x,H-l,z+.116,.496+k*.24,l-k*.616,.27,k%2?cap:trim,-a,.014,0,2)
    }
    if(outside)bossSeal(x,H-l+1.41,z+.351,1.09,0,true)
   })
  }
 }
 if(id!==1){
  for(let s of [-1,1]){
   let p=w*.392*s;
   const col=id===2?0xc13028:id===3?0x7acbff:0xf7b54c;
   near(198,()=>{
    let P=[p,H+.27,off-.171],L=id===0?14:38;
    for(let j=1;j<=L;j++){
     const Q=[p+sin(j*.329)*1.363+rd(-.373,.361),H-j*.596,off+rd(-.331,.022)];
     const R=[(P[0]+Q[0])*.5+rd(-.128,.119),(P[1]+Q[1])*.5,P[2]+.049];
     const width=.019+rd(.023,.047)*(1-j/L),c=tint(col,rd(.71,1));
     line(P,R,width*2.486,width*1.64,iron,29);
     line([P[0],P[1],P[2]+.07],[R[0],R[1],R[2]+.06],width*.558,width*.72,c,'lit');
     line([R[0],R[1],R[2]+.06],[Q[0],Q[1],Q[2]+.07],width*.543,width*.639,c,'lit');
     if(j%4===2)line(Q,[Q[0]+rd(-.872,.826),Q[1]-.697,off-.46],.022,.026,col,'gem');
     P=Q
    }
   })
  }
 }
}



// ---- 05-landmarks.js ----
// A3 • a true oval stack. Only the core is rectangular. Each remaining
// floor annulus is cut back to the stair/lift rectangle without a duplicate
// face beneath the two shafts.
function forumTower(b){
 const W=b.w/2,D=b.d/2,n=54,crown=80;
 onPlan(b,()=>{
  const C=9.51;mapShape('oval',0,0,b.w,b.d,0,b.id);
  for(let k=0;k<=b.n;k++){
   const y=b.y[k],height=k===b.n?0:b.y[k+1]-y;
   slabs({...b,w:2*C,d:2*C},k);
   let v=[],ix=[],theta=[];
   for(let j=0;j<n;j++)theta.push(j*TAU/n-PI/n);
   for(let u of [-1,1])for(let t of [-1,1])theta.push((atan2(t*D,u*W)+TAU)%TAU);
   theta.sort((a,b)=>a-b);theta.push(theta[0]+TAU);
   for(let i=0;i<theta.length;i++){
    const a=theta[i],x=W*sin(a),z=D*cos(a),f=C/max(abs(x),abs(z));
    const inner=[x*f,z*f];
    v.push(...xyz(inner[0],y+.034,inner[1]).toArray(),...xyz(x,y+.034,z).toArray());
    if(i){let j=2*i;ix.push(j-2,j-1,j,j-1,j+1,j)}
   }
   solid(polygonGeo(v,ix),k===b.n?0x776857:0x8c7863,'porcelain');
   for(let j=0;j<n;j++){
    const a=j*TAU/n;
    const x=W*sin(a)*cos(PI/n),z=D*cos(a)*cos(PI/n),t=atan2(W>0?D*sin(a):0,W*cos(a));
    const len=2*sin(PI/n)*hypot(W*cos(a),D*sin(a));
    frame(x,z,t,()=>{
     box(0,y-.172,0,len+.014,.398,.44,0x554c43,'metal');
     box(0,y+.091,.18,len+.019,.109,.26,brassB,'metal');
     if(j===0&&k===0||j===1&&k===0||j===n-1&&k===0){
      box(0,3.14+(height-3.14)/2,0,len+.019,height-3.14,.225,0x443e3d,25);
      box(0,3.022,.347,len+.029,.201,.899,bronze,'metal')
     }else if(height){
      box(0,y+.336,.03,len+.039,.622,.396,0x776554,'stone');
      box(0,y+(height+.32)*.5,-.012,len+.014,height-.841,.162,0x3c3936,25);
      block(0,0,len+.039,.23,y,y+height)
     }
     if(!k){
      dialSection(j,n,b,len);
      for(let h=0;h<2;h++){
       if((j===0||j===1||j===n-1)&&!h)continue;
       if(h&&j!==0&&j!==1&&j!==n-1)continue;
       const low=h?3.1:0;
       box(-len*.5,(low+b.H)/2,.36,.145,b.H-low,.59,0xb8ab97,'metal');
       box(-len*.5-.02,(low+b.H)/2,.664,.066,b.H-low,.076,j%6?brassA:0xc79c5b,'metal');
       if(j%3===0)box(-len*.5+.13,(low+b.H)*.5,.55,.045,b.H-low,.16,0xb28045,'lit')
      }
      if(j%3===0){
       box(0,b.H+1.331,.111,.129,2.911,.231,bronze,'metal');
       rod([0,b.H+2.72,.137],[0,crown,.316],.24,j%6?bronze:0x9aa69c,'metal',.036,7)
      }
     }
     if(k&&k<b.n&&k%4===0)box(0,y+.224,.493,len+.027,.232,.543,brassA,'metal');
     if(k===b.n){
      box(0,y+.52,.061,len+.024,.971,.24,0x5b5042,'stone');
      if(j%13>1)block(0,0,len,.25,y,y+1,0,'rail')
     }
    })
   }
  }
  const gap=D*cos(PI/n);
  for(let s of [-1,1]){
   wall(s*2.216,1.418,gap-.131,1.229,2.84,.188,0x303538,25);
   box(s*1.71,1.481,gap,.134,2.96,.401,bronze,'metal');
   lamp(s*3.1,gap+1.48,3.42,0xffae58);
   for(let j=0;j<4;j++){
    let x=s*(1.93+.38*j);
    line([x,2.91,gap+.43],[s*(.23+j*.16),6.74-j*.541,gap+.94],.146,.22,brassA,'metal')
   }
   const x=s*5.88;
   snare([[x+s*2.51,.08,gap+3.26],[x,.94,gap],[x-s*1.6,7,gap-.27],[x+s*2.54,14,gap-1.28],[x+s*1.22,19,gap-.44],[x,24,gap-.59]],.62,coal,true,4)
  }
  box(0,2.948,gap,3.67,.43,.529,bronze,'metal');
  pad(0,gap+1.67,9,5.54,0x807164,'tile',0,.047);
  stairCore(b);serviceCar(b)
 });
 b.site=site(b.id,b.name,b.x,b.z,0,'',b.kind)
}
function forumRoom(b,k,H){
 for(let j=0;j<22;j++){
  const t=TAU*j/22;
  if(j===0||j===11)continue;
  const x=sin(t)*(b.w/2-2.88),z=cos(t)*(b.d/2-3.72);
  frame(x,z,t,()=>{
   if(j%3===0){
    wall(0,H*.5,0,.491,H,.481,0x9d8067);roomLamp(.86,0,H,0xefc483,1)
   }else if(!k||k%4===0){
    box(0,.372,0,2.36,.728,.604,0x453733,'wood');
    box(0,.923,.361,2.33,.69,.139,k?0x695f53:0x6b3038,'cloth');
    block(0,0,2.36,.618,0,1.31);
    for(let j of [-1,1])box(j,.593,0,.084,.973,.891,bronze,'metal')
   }else studentDesk(0,0,2.05,j%2===0)
  })
 }
 for(let s of [-1,1]){
  frame(7.31*s,0,s*PI/2,()=>{
   if(k>0&&k%2){
    const z=3.5;
    wall(0,1.442,z,5.17,2.879,.224,0x504340,'wood');
    for(let j=-2;j<=2;j++)box(j*.74,1.323,z-.144,.138,2.494,.15,brassA,'metal')
   }
   for(let j of [-1,1])roomLamp(j*6,2.01,H,0xffc787,1)
  });
  for(let j=0;j<4;j++)box(4.74*s,H-.462,5+2.3*j,.112,.079,2.08,0xddac70,'lit')
 }
 for(let j=0;j<3;j++)ring(0,H-.42,8.27,2.19+j*.246,.017,j===1?0xffce7c:bronze,j===1?'lit':'metal',PI/2)
}
// E12 • shrinking, offset learning floors and the outdoor flights on the
// east and south edges. Full-depth lids over a setback would trap the player.
const terraceRuns=[],terraceLandings=[];
function tierSpec(b,k){
 const j=k<=0?0:k<3?1:k<5?2:3;
 const w=[b.w,75.6,67.1,54.4][j],d=[b.d,67.8,59.6,50.9][j];
 return {w,d,x:(w-b.w)*.5+j*.42,z:(d-b.d)*.5+j*.51}
}
function tierContains(b,k,q,extra=0){
 const a=tierSpec(b,k);
 return abs(q.x-a.x)<a.w*.5+extra&&abs(q.z-a.z)<a.d*.5+extra
}
function terraceHeight(b,q,y){
 let k=floorHere(b,y);
 while(k>0&&!tierContains(b,k-1,q,.02))k--;
 let h=b.y[k]+.063;
 for(const t of terraceLandings)if(t.h<y+.35&&abs(q.x-t.x)<t.w*.5+.1&&abs(q.z-t.z)<3.19)h=max(h,t.h+.063);
 return h
}
function terraceStep(x,z,y){
 for(let u of terraceRuns){
  if(abs(x-u.x)>u.len+8||abs(z-u.z)>u.len+8)continue;
  const t=((x-u.x)*u.dx+(z-u.z)*u.dz)/u.len;
  if(abs((x-u.x)*u.dz-(z-u.z)*u.dx)>u.w*.5||t<-.023||t>1.027)continue;
  const h=mix(u.lo,u.hi,clamp(t))+.072;
  if(h<=y+.39)return h
 }
 return null
}
function exteriorStair(b,x,z,X,Z,w,from,to){
 const lo=b.y[from],hi=b.y[to],len=hypot(X-x,Z-z),dx=(X-x)/len,dz=(Z-z)/len,p=xyz(x,0,z);
 const u={x:p.x,z:p.z,dx,dz,w,len,lo,hi,from,to};
 terraceRuns.push(u);
 const n=ceilN((hi-lo)/.166);
 frame(x,z,atan2(dx,dz),()=>{
  if(!from)box(0,hi-.123,len+.251,w,.294,.502,0x847666);
  line([0,lo-.174,0],[0,hi-.174,len],w,.281,0x56483b,'stone');
  for(let i=0;i<n;i++){
   const h=mix(lo,hi,(i+1)/n),d=len*(i+.5)/n;
   box(0,h-.137,d,w,.259,len/n+.004,0x877e70);
   box(0,h-.037,d-len*.5/n,w,.051,.039,i%6===0?0xe6af70:brassA,i%6===0?'lit':'metal')
  }
  for(let s of [-1,1]){
   let X=(w*.5+.072)*s;
   for(let j=0;j<=n;j+=4)box(X,mix(lo,hi,j/n)+.472,len*j/n,.059,1.117,.069,brassA,'metal');
   for(let v of [.52,1.012])line([X,lo+v,0],[X,hi+v,len],.067,.079,v===.52?oil:brassA,'metal');
   frame(X+s*.74,-.79,0,()=>lamp(0,0,3.21,0xf0b45e),lo)
  }
 });
 return u
}
function deckPlate(b,k,t){
 if(k<=0){slabs(b,k);return}
 const a=9.37,y=b.y[k],left=t.x-t.w/2,right=t.x+t.w/2,top=t.z-t.d/2,bottom=t.z+t.d/2;
 slabs({...b,w:2*a,d:2*a},k);
 floorPart((left-a)*.5,t.z,-a-left,t.d,y);
 floorPart((right+a)*.5,t.z,right-a,t.d,y);
 floorPart(0,(top-a)*.5,2*a,-a-top,y);
 floorPart(0,(bottom+a)*.5,2*a,bottom-a,y)
}
function stackPanel(b,k,cx,cz,yaw,w,exit){
 const y=b.y[k],h=b.y[k+1]-y;
 frame(cx,cz,yaw,()=>{
  archiveBay(k,w,h,exit,yaw);
  function segment(x,n){
   if(n<.02)return;
   box(x,.441,.16,n,.827,.618,0x676152);
   box(x,h/2+.137,0,n,h-1.214,.191,0x53443c,25);
   block(x,0,n,.233,0,h);
   let u=max(1,round(n/(k>4?.932:1.76)));
   for(let j=0;j<u;j++){
    const X=x+n*((j+.5)/u-.5);
    box(X,h*.5,.25,.092,h,.382,k>4?0xb6aa97:brassA,'metal');
    if(j%4===1)box(X,h*.528,.481,.046,h*.636,.093,0xc39b5e,'metal')
   }
  }
  if(exit!==undefined){
   for(let s of [-1,1]){
    let len=w*.5-exit*s-1.598;
    segment(exit+s*(1.598+len*.5),len);
    box(exit+s*1.693,1.471,.2,.227,2.964,.71,bronze,'metal')
   }
   box(exit,(h+2.77)/2,0,3.21,h-2.77,.25,0x554d4a,25);
   box(exit,2.899,.896,4.32,.251,2.211,brassA,'metal');
   box(exit,2.744,1.901,4.36,.056,.081,0xeec987,'lit');
   glow(exit,2.56,1.156,3.7,0xfec483,.56);
   if(k)permanentGate(exit,.023,0,3.146,2.739,'E12.step.'+k+'-'+yaw.toFixed(2))
  }else segment(0,w);
  box(0,h-.312,.012,w,.684,.604,0xb6ae9c);
  box(0,h-.651,.29,w,.079,.222,0x61412c,'metal');
  if(k%2===0)box(0,h-.239,.57,w+.77,.183,.53,0xa7967c,'metal')
 },y)
}
function stackedLibrary(b){
 onPlan(b,()=>{
  mapShape('library',0,0,b.w,b.d,0,b.id);cuts.push(b);
  for(let k=-1;k<=b.n;k++){
   const t=tierSpec(b,k),{x,z,w,d}=t;
   deckPlate(b,k,tierSpec(b,k-1));
   if(k<0||k===b.n)continue;
   const isEntry=k===1||k===3||k===5;
   stackPanel(b,k,x,z+d/2,0,w,k===0?0:isEntry?1-x:undefined);
   stackPanel(b,k,x,z-d/2,PI,w,undefined);
   stackPanel(b,k,x+w/2,z,PI/2,d,isEntry?z+5:undefined);
   stackPanel(b,k,x-w/2,z,-PI/2,d,undefined);
   if(k===6)for(let s of [-1,1]){
    box(x+s*(w*.5-.26),b.y[k+1]+.136,z,.625,.775,d+.55,0x70695a,'metal');
    box(x,b.y[k+1]+.136,z+s*(d/2-.26),w+.33,.775,.625,0x70695a,'metal')
   }
  }
  const W=b.w/2,D=b.d/2;
  for(let x of [-24,22])exteriorStair(b,x,D+12.04,x,D+.5,9.62,0,1);
  exteriorStair(b,-W-12.07,8,-W-.5,8,9.74,0,1);
  exteriorStair(b,2,-D-12.03,2,-D-.5,8.36,0,1);
  for(let j=0;j<2;j++){
   let k=1+j*2,t=tierSpec(b,k),prev=tierSpec(b,k-1),z=t.z+t.d/2,x=t.x+t.w/2;
   const a=(x+prev.x+prev.w/2)/2,sg=j===0?-1:1;
   exteriorStair(b,a,sg*-16,a,sg*9,min(5.12,prev.w-t.w-1.62),k,k+2);
   // Cut an opening in the outer wall at the head of this flight.
   const X=x-.076,Z=sg*9;
   floorPart(a,Z,(a-X)*2,6.27,b.y[k+2],.291,0x7b6f5e);
   terraceLandings.push({x:a,z:Z,w:(a-X)*2,h:b.y[k+2]});
   for(let u=-34;u<5;u+=5.946){
    box(u,b.y[k]+.337,z+4.43,2.89,.621,.633,0x564a37,'stone');
    bush(u,z+4.43,1.21,0x62583d,b.y[k]+.616)
   }
  }
  stairCore(b);serviceCar(b);
  // Chased ginkgo, suspended over the three setbacks.
  for(let k of [0,2,4,6]){
   const {x,z,w,d}=tierSpec(b,k),y=b.y[k+1];
   for(let s of [-1,1]){
    const a=x+s*(w*.5-.812),Z=z+d*.5+.736;
    box(a,y-1.99,Z-.331,.589,4.373,.662,0x5a463d,29);
    bronzeWing(a,y-1.219,Z+.094,5.613,-s,0,.772);
    quill(a,y-1.954,Z+.053,.791,4.146,.291,0x997648,s*.018,.084,0,2);
    brazier(a,y+.056,Z+.019,.916,0,k===0);
   }
  }
  for(let j=0;j<6;j++){
   const a=tierSpec(b,b.n);
   box(a.x,a.w*.014+b.H,a.z-20+j*2.61,a.w-1.83,.342,1.23,0x554a41,'metal')
  }
 });
 b.site=site(b.id,b.name,b.x,b.z,0,'',b.kind)
}


// ---- 05-meridian.js ----
// The auditorium louvres remain in their actual tangential orientation.
// Tapered inlays follow the exterior face of each surviving stone fin.
function hallLeaf(i,r,turn){
 const id=6,[iron,cap,trim,flag]=guild[id];
 frame(0,r,turn,()=>{
  frame(-.438,0,-PI/2,()=>{
   box(0,.411,.066,6.69,.786,.135,iron);
   box(0,15.343,.077,6.737,.59,.185,cap,29);
   for(let s of [-1,1]){
    const x=s*3.174;
    box(x,7.997,.126,.217,15.664,.366,iron,29);
    box(x,8.312,.327,.048,13.516,.059,trim,29);
    quill(x,6,.472,.45,8.231,.132,cap,s*.137,.023,0,2);
    quill(x,5.65,.533,.14,6.893,.053,trim,s*.292);
    for(let y of [.842,1.078,5.246,14.561])box(x,y,.169,.481,.135,.452,trim,29)
   }
   near(205,()=>{
    vaultRib(.023,7.718,.249,6.04,6.93,.654,cap,3);
    vaultRib(.023,7.667,.499,5.67,6.74,.268,trim,3,true);
    for(let s of [-1,1]){
     quill(s*.162,.566,.297,1.124,7.614,.241,iron,-s*.32,.025,0,2);
     quill(s*.21,1.064,.304,.256,6.195,.289,trim,-s*.305,.017);
     quill(s*1.611,.527,.307,1.054,3.297,.169,cap,-s*.17,.019,0,1)
    }
    quill(.16,.641,.318,.728,6.984,.246,cap,.011,.012,0,2);
    if(i%3===0){
     bossSeal(0,9.341,.419,1.356,id,true);
     quill(0,10.38,.699,.49,3.237,.197,trim,.041,.018,0,2);
     for(let s of [-1,1]){
      quill(s*1.031,8.957,.662,.214,2.231,.161,trim,-s*.302,0,0,1);
      quill(s*.711,8.294,.661,.186,3.967,.145,cap,PI-s*.431,.019)
     }
    }else{
     pennant(0,12.323,.527,2.359,i%4===1?7.21:5.263,i%4?flag:0x723338,i%6);
     rod([-1.43,12.291,.417],[1.43,12.291,.417],.074,trim,29)
    }
   })
  })
 });
 if(i%3===0){
  box(1.911,2.398,r+2.864,.596,4.814,.527,iron,29,turn);
  brazier(2.023,4.894,r+2.981,.882,6)
 }
}
function hallArc(i){
 const id=6,[iron,cap,trim,flag]=guild[id];
 frame(0,31.62,0,()=>{
  chapterLeaf(0,3.676,.665,8.128,8.524,id,true);
  for(let s of [-1,1]){
   box(2.018*s,1.806,.239,.498,3.487,.610,iron,29);
   quill(2.05*s,2.934,.482,.443,4.94,.153,cap,-s*.327);
   pennant(s*3.92,10.36,.847,1.132,6.82,flag,i===0?3:2)
  }
 });
 frame(0,44.226,0,()=>{
  vaultRib(0,7.327,.216,10.872,7.782,.559,0x594439,0);
  vaultRib(0,7.397,.582,10.672,7.471,.136,trim,0,true);
  for(let s of [-1,1]){
   box(s*5.44,3.726,.191,.724,7.52,.694,iron,29);
   box(s*5.441,3.93,.576,.252,7.66,.105,cap,29);
   quill(s*5.439,1.74,.617,.431,10.17,.189,trim,s*.014);
   quill(s*5.422,7.356,.692,.586,4.789,.224,cap,s*.42);
   block(s*5.44,.191,.72,.685,0,7.54);
   pennant(s*3.89,9.116,.477,1.387,5.225,0x672f2b,i%4)
  }
  bossSeal(0,13.76,.491,1.409,0,true)
 })
}
function finalRecital(){
 // Broken ranks of organ pipes and a petrified sweep of stage curtains.
 const cap=0x72523c,trim=0xba9557;
 for(let s of [-1,1]){
  for(let j=0;j<13;j++){
   let x=s*(6.698+j*.581),t=abs(sin(.248*j+1.725)),
       h=3.224+8.67*t,z=-19.34+1.672*t;
   cyl(x,.581+h*.5,z,.242,h,0x624335,29,13);
   for(let y of [1.611,h+.063,h+.424])cyl(x,y,z,.284,.188,trim,29,13);
   box(x,h-.308,z+.243,.219,.319,.039,0x231c1f,29)
  }
  mourner(s*10.321,.604,-14.989,5.636,-s*.36,6);
  bronzeWing(1.911*s,7.913,-18.786,8.513,s,0,2.356)
 }
 bossSeal(0,7.336,-18.237,2.956,6,true);
 for(let j=0;j<24;j++)frame(0,0,TAU*j/24,()=>{
  const a=j*4.819;
  quill(0,15.646,30.972,1.956,20.91,.34,j%3?cap:trim,.008,-PI/2,0,2);
  rod([0,14.48,15.2],[0,15.712,30.91],.123,cap,29,.728,8);
  if(!(j%2)){
   let y=10.782+1.471*sin(a);
   rod([0,y,10.317],[0,14.414,10.317],.032,trim,29);
   quill(0,y+.113,10.318,.593,1.77,.29,0xf7b76a,PI,0,0,0,'lit');
   ring(0,y,10.32,.477,.052,cap,29);
   glow(0,y-.492,10.32,4.141,0xffbd76,.266)
  }
 });
 for(let j=0;j<60;j++){
  const a=TAU*j/60;let x=44.819*sin(a),z=44.819*cos(a);
  frame(x,z,a,()=>{
   box(0,16.02,.017,4.697,.173,.221,cap,29);
   box(0,16.753,.023,4.71,.089,.151,trim,29);
   for(let k of [-1,1]){
    line([k*1.355,16.078,.142],[k*.028,16.622,.148],.068,.065,trim,29);
    quill(k*1.572,16.09,.148,.316,1.237,.137,cap,k*.312)
   }
   if(j%3===0)bossSeal(0,16.368,.199,.337,0)
  })
 }
}
// Rhythm along E10 takes its colours from the schools facing it.
function colonnade(i,a,r,w,dir,open,entrance){
 const id=a< -1.359?6:a<-.669?5:a<.328?7:9;
 const [iron,cap,trim,rag,gem]=guild[id];
 frame(0,r,dir<0?PI:0,()=>{
  const hh=22.8,x=w/2;
  for(let k of [7.315,22.71]){
   box(0,k,1.652,w+.127,.206,.32,iron,29);
   box(0,k+.126,1.827,w+.163,.046,.155,trim,29)
  }
  box(x,14.821,1.518,.341,15.683,.839,iron,29);
  if(i%2===0){
   quill(x,9.284,1.812,.724,14.368,.393,cap,.011,.017,0,2);
   quill(x,13.183,2.116,.181,9.672,.172,trim,.011,.018);
   for(let s of [-1,1])quill(x,11.023,1.976,.446,5.966,.196,cap,s*.42,.023,0,2)
  }
  vaultRib(0,16.737,1.556,w*.99,5.814,.663,cap,2);
  near(167,()=>{
   vaultRib(0,16.76,1.943,w*.927,5.524,.186,trim,2,true);
   if(i%3===0)bossSeal(0,19.354,1.916,.997,id,true);
   else{
    quill(0,22.429,1.848,.726,4.53,.219,trim,PI,.074,0,0);
    if(i%3===1)pennant(.137,17.718,1.674,1.959,8.726,rag,i%5)
   }
  });
  if(!open){
   chapterLeaf(0,3.493,.529,w-.173,3.387,id,i%4===0);
   box(x,1.733,.385,.347,3.51,.727,iron,29);
   if(i%4===1)brazier(x,3.893,.84,.647,id,false)
  }
  if(entrance>=0){
   bossSeal(0,5.399,.886,.802,id,true);
   for(let s of [-1,1]){
    quill(s*1.784,2.892,.827,.398,3.639,.137,cap,s*.22);
    box(1.732*s,1.459,.539,.237,2.963,.719,iron,29);
    box(1.74*s,1.543,.931,.052,2.74,.068,trim,29);
    pennant(x*s-.246*s,6.756,.902,.981,4.224,rag,id%5)
   }
  }
 })
}
function orbitCage(){
 const trim=0xb79052,iron=0x433a32;
 for(let j=0;j<3;j++){
  let r=6.31-j*.968;
  ring(0,95.721,0,r,.0147,j===1?0xfac270:trim,j===1?'lit':29,.491+j*.733,.62+.762*j,.821,84)
 }
 for(let s of [-1,1]){
  quill(4.164*s,82,1.456,.842,17.362,.438,trim,s*.197,.114,0,2);
  pennant(4.12*s,80.239,1.126,1.786,19.142,0x66303b,s+3);
  box(2.018*s,1.527,10.686,.247,3.062,.467,iron,29);
  quill(2.018*s,1.38,10.893,.266,3.922,.153,trim,.033*s)
 }
 vaultRib(0,3.261,10.574,6.562,4.941,.588,iron);
 vaultRib(0,3.302,10.861,6.26,4.672,.163,trim,0,true);
 bossSeal(0,6.822,10.962,.928,9,true)
}


// ---- 05-shells.js ----
// Outer shells. Solid lintels, set-back glazing and deep fins stay in place
// while the room interiors are streamed separately by storey.
const pale=0xd1cabd,limestone=0xb0ac9e,oil=0x33353a,bronze=0x957653;
function faceWall(x,z,a,w,h,y,c=limestone,kind='stone',depth=.22){
 if(w<.02||h<.02)return;
 box(x,y+h/2,z,w,h,depth,c,kind,a);block(x,z,w,depth,y,y+h,a)
}
function shellEdge(b,x,z,a,w,side,options={}){
 if(w<=.16)return;
 const {kind,hue:c,H}=b,isFlat=kind==='flat',isH=kind==='college',lab=kind==='lab',e=options.end;
 const pane=isH?35:isFlat?36:lab?37:kind==='food'||kind==='library'?38:25;
 const glazing=lab?[0x354b54,0x3f5055,0x3a5553,0x516265][b.school]:isH?0x3a5057:isFlat?0x304958:0x45585b;
 const tone=isH?[0xad916a,0x778273,0x915246,0x7e8994][b.index]:lab?0xa9a395:kind==='villa'?0x907052:isFlat?0x908577:0x968777;
 const spine=lab&&e&&side===b.joinSide;
 const n=max(1,round(w/(lab?3.62:isH?(b.index===2?5.33:3.78):isFlat?3.84:3.31))),step=w/n;
 frame(x,z,a,()=>{
  let f=options.front,senate=f&&b.id==='A1';
  const arcade=groundArcade(b,w,side,options);
  for(let k=0;k<b.n;k++){
   const y=b.y[k],h=b.y[k+1]-y,t=k===0;
   if(t&&arcade)continue;
   const frontGap=f&&t,walkout=(spine||options.passage&&k>0||options.end&&t&&b.kind==='college');
   const passage=frontGap?(senate?2.84:1.61):walkout?2.04:0;
   const wingEnd=options.wingEnd;
   const bottom=lab?1.05:isFlat?.52:isH?.61:.76;
   const lintel=lab?1.16:isH?.64:isFlat?.48:.73;
   const height=h-lintel-bottom;
   const solidEnd=e&&!isH&&(lab||isFlat||kind==='library')&&!wingEnd;
   if(passage){
    let half=w/2-passage;
    for(let s of [-1,1]){
     block(s*(passage+half/2),0,half,.326,y,y+h);
     if(solidEnd){
      box(s*(passage+half/2),y+h/2,0,half,h,.34,0xcfc9bc);
      continue
     }
     box(s*(passage+half/2),y+bottom/2,.033,half,bottom,.37,tone);
     box(s*(passage+half/2),y+bottom+height/2,0,half,height,.172,glazing,pane)
    }
    if(solidEnd)box(0,y+h-.55,0,passage*2,1.1,.36,tone);
    if(frontGap){
     const top=senate?4.235:2.72;
     box(0,y+top+(h-top)*.5,0,passage*2,h-top,.24,GLASS,25);
     block(0,0,2*passage,.21,y+top,y+h)
    }
   }else{
    if(!k||k===1&&(f||isH&&e||arcade))block(0,0,w,.304,y,(f||options.passage)&&k===0?h:H);
    if(solidEnd){
     box(0,y+h/2,0,w,h,.29,tone);
     near(154,()=>{if(lab)for(let j=0;j<floor(w/.66);j++)box(-w/2+.37+j*.66,y+h/2,.163,.067,h,.083,0xb4aea2)});
     continue
    }
    box(0,y+bottom/2,.039,w,bottom,.39,tone);
    box(0,y+bottom+height/2,0,w,height,.158,glazing,pane)
   }
   box(0,y+h-lintel/2,.03,w,lintel,.398,tone);
   const lineColor=isFlat?0x57534a:lab?c:isH?tint(c,.81):0x897962;
   near(isFlat?198:240,()=>{
    box(0,y+bottom+.016,.241,w,.107,.18,lineColor,'metal');
    box(0,y+h-lintel,.15,w,.089,.225,0x524c42,'metal');
    if(lab){
     for(let j=0;j<3;j++)box(0,y+bottom+height*(.13+j*.332),.395,w,.151,.159,lineColor,'metal');
     for(let j of [.27,.68])box(0,y+bottom+height*j,.166,w,.043,.113,0x362e29,'metal')
    }
   });
   near(isFlat?147:177,()=>{
    for(let j=0;j<n;j++){
     let x=-w/2+(j+.5)*step,u=x-step*.5;
     if(passage&&abs(x)<passage+step*.39)continue;
     if(isH){
      let i=b.index,vary=(j*3+k*5)%7;
      let shape=i===0?.38:i===1?.22:i===2?.31:vary<3?.77:.19;
      box(u,y+bottom+height/2,.23,i===3?.89:i===2?.36:.53,height+.08,.71,tone);
      box(x,y+bottom+height/2,.091,.067,height,.157,0x373433,'metal');
      box(x,y+bottom,.312,step-.12,.17,shape+.55,vary===3?c:tone);
      box(x,y+h-lintel,.311,step-.12,.13,shape+.55,i===2?tone:c);
      if(i===0){
       for(let q=0;q<3;q++)box(u+.21+q*.116,y+h/2,.784,.081,h,.304,0xa67644,'metal',.21)
      }else if(i===1){
       if((j+k)%5<2){
        box(x,y+bottom+.22,.473,step*.87,.44,.58,0x786c54,'stone');
        if(k<5&&j%2)crown(x,y+bottom+.64,.738,.84,.466,0x477744)
       }
       box(u+.37,y+h/2,.53,.183,h,.58,0x616d52,'metal',-.34)
      }else if(i===2){
       for(let s of [-1,1])for(let q=0;q<5;q++){
        const ps=m=>{let t=PI*m/10;return [x+s*(step*.5-.85+.68*cos(t)),y+h-lintel-.62+.66*sin(t),.586]};
        line(ps(q),ps(q+1),.183,.233,0xa96859,'stone')
       }
      }else{
       const col=vary<3?0x853f32:vary===6?0x345678:tone;
       for(let d of [-1,1])box(x+d*(step/2-.39),y+h/2,.484,.161,height+.19,.46,col);
       if(vary<3)box(x,y+bottom+.28,.69,step-.81,.16,.374,col,'metal')
      }
     }else if(isFlat){
      let balcony=(j%4===2||j%4===1)&&!e;
      box(u,y+h*.5,.264,j%3?.21:.36,h,balcony?.91:.61,j%5?0xb6afa3:0xa5794c);
      box(x,y+bottom+height*.51,.113,.09,height,.16,0x594c3e,'metal');
      if(balcony){
       box(x,y+.084,.726,step,.20,1.56,0xada89c);
       box(x,y+.617,1.385,step,.935,.052,0x495c64,'glass');
       box(x,y+1.138,1.39,step,.074,.095,oil,'metal');
       box(u,y+.571,1.397,.044,1.139,.092,INK,'metal');
       if((k*5+j)%11===4){
        box(x-.516,y+1.91,1.13,1.144,1.27,.039,k%2?0x705145:0xaba79c,'cloth',.124,.055,.073);
        box(x,y+2.57,1.018,step,.043,.034,0x7a715d,'metal')
       }
      }
     }else{
      box(u,y+h*.5,.14,.116,h,.271,0x5e605a,'metal');
      if(lab||kind==='teaching'){
       box(x,y+h*.499,.092,.074,height,.172,0x5c635d,'metal');
       const v=j%3===0;
       if(v)box(u,y+h*.5,.46,.46,h,.981,0xb0aba4);
       if(lab&&j%5===2)for(let q=0;q<4;q++)box(x-step*.45+q*.259,y+h*.53,.469,.085,height,.507,tint(c,.97),'metal',.31)
      }
     }
    }
   })
  }
  if(senate)administrationPortal(b);else throughWall(b,w,side,options);
  if(e&&lab&&!spine){
   for(let s of [-1,1]){
    const u=(w*.483)*s;
    box(u,H*.51,.721,1.16,H*1.02,1.41,pale);
    box(u-s*1.08,H*.5,.261,.517,H,.511,0x8f887b);
    box(u-s*.63,H*.5,.072,.112,H,.48,oil,'metal')
   }
  }
  box(0,H+.125,.163,w,.344,.692,tone);
  // Breaches in the parapet are actual walk-off points.
  for(let s of [-1,1]){
   if(w<8.3)continue;
   const len=w*.5-2.55;
   box(s*(len*.5+2.55),H+.444,.04,len,.777,.236,tone);
   box(s*(len*.5+2.55),H+.842,.057,len,.068,.306,bronze,'metal');
   const b0=block(s*(len*.5+2.55),.02,len,.2,H,H+.782,0,'rail');b0.jumpable=true
  }
  if(w>11.4&&options.front&&!senate){
   let beam=min(10.8,w*.68),y=min(b.y[1]-.42,3.83);
   for(let j of [-1,1]){
    let a=j*1.734;
    box(a,1.39,.173,.228,2.79,.561,bronze,'metal');
    box(1.933*j,1.726,.155,.112,3.44,.478,oil,'metal');
    box(1.933*j,1.736,.411,.046,3.14,.041,0xffd381,'lit');
    if(b.kind!=='villa'){
     box(.428*beam*j,y/2,1.738,.297,y,.284,INK,'metal');
     block(.428*beam*j,1.738,.291,.28,0,y);
     for(let u of [.21,1.55,2.38])box(.428*beam*j,u,1.738,.343,.083,.334,bronze,'metal')
    }
   }
   box(0,2.806,.191,3.71,.218,.501,bronze,'metal');
   box(0,y,1.659,beam,.343,3.762,isH?c:0x524c43,'metal');
   box(0,y-.209,3.45,beam-.23,.078,.081,0xe9ab59,'lit');
   for(let k=0;k<9;k++)box((k-4)*beam*.1,y-.216,1.631,.061,.064,3.51,0x8e7252,'metal');
   glow(0,y-.66,1.483,3.6,0xffb96a,.49);
   pad(0,2.51,beam+1.52,5.2,0x8d8476,'tile',0,.049);
   for(let j of [-1,1]){
    if(!isFlat||b.index%3===0)tuft(j*(beam*.5+.37),1.45,.89);
    if(w>=20)lamp(j*(beam*.5+.78),2.3,3.1,0xffce8b)
   }
   scatterField(2.61,.834,3.51,2.17,32,isH?b.index+1:0)
  }
 })
}
function exterior(b){
 // These belong to the street-facing facade. Keep them when the room
 // furnishing and floor labels behind them are streamed out.
 onPlan(b,()=>mainDoors.set(b.id,permanentGate(0,b.d/2,0,b.id==='A1'?5.619:3.165,b.id==='A1'?4.214:2.724,b.id+'.front')));
 if(b.oval)return forumTower(b);
 if(b.kind==='library')return stackedLibrary(b);
 onPlan(b,()=>{
  let w=b.w,d=b.d;
  for(let k=b.basement?-1:0;k<=b.n;k++)slabs(b,k);
  if(b.basement)cuts.push(b);
  const rects=rectangles(b);
  for(let [x,z,W,D] of rects)mapShape(b.kind,x,z,W,D,0,b.id);
  if(b.kind==='lab'){
   for(let s of [-1,1]){
    const yaw=s<0?PI:0,z=d*s*.5,g=-b.joinSide;
    const spans=[[-w/2,-10],[-10,10],[10,w/2]];
    if(labCross[b.id].includes(s)){
     if(g>0)spans.splice(2,1,[10,w/2-7.34],[w/2-7.34,w/2]);
     else spans.splice(0,1,[-w/2,-w/2+7.34],[-w/2+7.34,-10])
    }
    for(let [l,r] of spans)shellEdge(b,(l+r)*.5,z,yaw,r-l,s,{front:l===-10&&s>0,passage:abs(r-l-7.34)<.02})
   }
  }else{
   shellEdge(b,0,-d/2,PI,w,-1,{back:true});
   const left=b.wings[0]?.width||0,right=b.wings[1]?.width||0;
   shellEdge(b,(left-right)*.5,d/2,0,w-left-right,1,{front:true})
  }
  for(let s of [-1,1]){
   shellEdge(b,s*w/2,0,s*PI/2,d,s,{end:true});
  }
  for(let u of b.wings){
   let q=(d+u.len)/2;
   for(let j of [-1,1]){
    const x=u.x+u.width*j/2;
    if(u.s===-1&&j===1){
     shellEdge(b,x,q-3.16,PI*.5,u.len-6.32,1,{wing:true,court:true});
     veranda(b,x,d*.5+u.len-3.16)
    }else shellEdge(b,x,q,PI*j/2,u.len,j,{wing:true,court:j===-u.s})
   }
   shellEdge(b,u.x,d/2+u.len,0,u.width,1,{wingEnd:true})
  }
  stairCore(b);serviceCar(b);
  if(b.kind==='lab')labRoof(b);
  else if(b.kind==='flat'||b.kind==='college')homeRoof(b);
  else publicRoof(b);
  if(b.kind!=='villa')scars(b)
 });
 b.site=site(b.id,b.name,b.x,b.z,0,'',b.kind)
}
function labRoof(b){
 let W=b.w,D=b.d,H=b.H;
 for(let s of [-1,1]){
  let z=s*(D/2-2.03);
  box(0,H+1.89,z,W,1.19,.7,pale);
  box(0,H+2.4,z-s*1.14,W+.18,.27,3.01,0xd4d2c9);
  for(let j=0;j<4;j++)box(0,H+2.63,z-s*(j*.67+.14),W-.15,.21,.27,0x77776f,'metal');
  for(let u=-W/2+.4;u<W/2;u+=5.41)box(u,H+.73,z,.27,1.47,.34,0xc2bdb6);
  for(let u of [-1,1]){
   box(u*(W/2-.38),H+1.144,z-s*3.52,.69,2.284,8.09,IVORY);
   box(u*(W/2-.38),H+2.343,z-s*3.52,1.4,.42,8.6,pale)
  }
 }
 for(let i=-W/2+5.8;i<W/2-5;i+=7){
  if(abs(i)<9)continue;
  near(210,()=>{
   for(let k of [-1,1]){
    let z=k*(D*.5-6.46);
    box(i,H+.627,z,5.8,1.23,3.05,0x5a605e,'metal');
    for(let s of [-1,1]){
     let p=i+s*1.36;
     cyl(p,H+1.323,z,1.147,.29,0xb3aa9c,'metal',14,1);
     cyl(p,H+1.512,z,.935,.126,0x302c2b,'metal',14,1);
     for(let j=0;j<4;j++)box(p,H+1.619,z,1.82,.057,.095,0x6c6e65,'metal',j*.7854)
    }
    block(i,z,5.82,3.06,H,H+1.48)
   }
  })
 }
}
function homeRoof(b){
 let H=b.H,w=b.w;
 if(b.kind==='college')orchardRoof(b);
 for(let s of [-1,1]){
  let x=s*w*.327;
  box(x,H+.71,-2.411,3.45,1.42,2.23,0x847a6a,'metal');
  block(x,-2.411,3.45,2.23,H,H+1.431);
  for(let t of [-1,1])cyl(x+t*.91,H+1.53,-2.411,.656,.211,oil,'metal',14);
  if(b.kind==='college'){
   for(let j=0;j<12;j++)box(x-1.59+j*.29,H+.74,-1.224,.104,1.24,.15,0x564a3c,'metal');
   for(let j of [-1,1])box(x+j*3.26,H+1.055,3,.058,2.129,.047,bronze,'metal');
   box(x,H+2.11,3,6.63,.037,.033,bronze,'metal');
   for(let j=0;j<3;j++)tornBanner(x+j*1.21-1.21,H+2.08,3.02,.978,1.4,j%2?b.hue:0x604f3f,'')
  }
 }
}
function publicRoof(b){
 let H=b.H,w=b.w,d=b.d;
 if(b.kind==='atrium'){
  const r=min(w,d)*.422;
  for(let j=0;j<7;j++){
   cyl(0,H+.212+j*.439,0,r*(1-j*.104),.431,j%2?0x887f70:0xa29c8e,'metal',62,.958);
   ring(0,H+.361+j*.439,0,r*(1-j*.104),.007,j%3===1?GOLD:0xc3baaf,j%3===1?'lit':'metal',PI/2,0,0,72)
  }
  for(let s of [-1,1]){
   for(let i=0;i<62;i++){
    let u=i/61,x=w*(u-.5),base=sin(PI*u)*H*.57+.41;
    let y=s===1?H-base:base;
    let Y=s===1?H:0;
    let q=[x,y,s*(d/2+2.46)];
    box(x,(y+Y)/2,q[2],.334,abs(y-Y),1.187,b.id==='A1'?0xc2bcb5:0xa07853,'metal',.049*x);
    if(i){
     let t=(i-1)/61,v=sin(PI*t)*H*.57+.41;
     line([w*(t-.5),s===1?H-v:v,q[2]],q,.411,1.21,0x8c6146)
    }
   }
  }
 }
 if(b.kind==='gym'){
  const f=(u,v)=>[w*(u-.5)*1.066,H+6.1*(2*u-1)**2+.71+1.22*cos(PI*v),d*(v-.5)*1.131];
  let v=[],idx=[];
  for(let i=0;i<=48;i++)for(let j=0;j<=8;j++){
   let k=i*9+j;v.push(...xyz(...f(i/48,j/8)).toArray());
   if(i&&j)idx.push(k-10,k-9,k,k-10,k,k-1)
  }
  solid(polygonGeo(v,idx),0xaaa49a,'metal');
  for(let j of [.0,1.])for(let i=0;i<48;i++)line(f(i/48,j),f((i+1)/48,j),1.24,1.156,0xbbb7af)
 }
}
function scars(b){
 const lab=b.kind==='lab',H=b.H,w=b.w,d=b.d;
 const sides=b.kind==='college'?[-1,1]:[pick([1,-1])];
 for(let s of sides){
  if(w<20)continue;
  frame(0,s*d/2,s<0?PI:0,()=>{
   let x=(w*.28)*pick([-1,1]);
   const sz=min(1,w/44),c=b.kind==='college'?[0xb68838,0x577c40,0x974630,0x596974][b.index]:0x637243;
   if(b.kind!=='flat'||b.index%2===0)for(let i=0;i<(lab?7:3);i++){
    let y=b.y[1+floor(rd(0,max(1,b.n-1)))]+.61;
    if(y>H-2)continue;
    brokenPane(x+rd(-4.11,4.31)*sz,y,1.023,rd(1.79,3.15),rd(1.6,2.43),true)
   }
   if(lab||b.kind==='college'||b.kind==='food'||choose(.36)){
    const q=b.kind==='flat'?1.66:.683;
    let pts=[[x+rd(-3,3),.064,q+3.3],[x,1.47,q+.4],[x-2,3.4,q+.35],[x+.7,H*.36,q],[x+3.1,H*.57,q+.7],[x+1.25,H*.66,q],[x+4.2,H*.88,q],[x+7,H+.146,q+.14]];
    snare(pts,rd(.36,.87),darkBark,b.kind==='college',3);
    fallingGarden(x+2,H-.01,q,4.7,8,c);
    scatterField(x,2,4.71,3.27,69,lab?0:1)
   }
  })
 }
}



// ---- 05-tracery.js ----
// Cast-iron tracery. The flat recess, the moulding and its bright edges are
// one swept asymmetric profile. Build each pattern once and instance it.
function leadwork(pattern){
 return G('relic-leadwork'+pattern,()=>{
  const p=[],uv=[],ix=[];
  function spline(fn,n,s){
   const k=p.length/3;
   for(let j=0;j<=n;j++){
    let t=j/n,[x,y]=fn(t),[x1,y1]=fn(t+.0002);
    const len=max(.0000001,hypot(x1-x,y1-y));
    const dx=(y1-y)/len,dy=(x-x1)/len;
    const z=.02*sin(t*PI);
    for(let [u,h] of [[-1,-.49],[-.77,.36],[-.1,.868],[.76,.42],[1,-.39]]){
     const i=p.length/3,a=i-k;
     p.push(x+u*dx*s,y+u*dy*s,h+z);uv.push((a%5)/4,t);
     if(j&&a%5)ix.push(i-6,i-5,i,i-6,i,i-1)
    }
   }
  }
  function arc(x,y,w,h){
   for(let s of [-1,1])spline(t=>[x+s*.5*w*(1-t*t*(1.21-.21*t)),y+h*t*(1.21-.21*t)],10,.0094);
  }
  function orbit(x,y,r,n=21){
   spline(t=>[x+r*cos(TAU*t),y+r*sin(TAU*t)],n,.008)
  }
  if(pattern===0){ // Residential lancets
   for(let s of [-1,1]){
    arc(s*.221,.018,.437,.572);
    spline(t=>[s*(.435-.243*t-.192*t*t),.016+.924*t],10,.0076);
    spline(t=>[s*(.37*sin(PI*t)*(.731+.29*t)),.018+.587*t],13,.0068)
   }
   orbit(0,.714,.114);
   spline(t=>[0,.019+t*.585],1,.012)
  }else if(pattern===1){ // Folded prism
   for(let s of [-1,1]){
    spline(t=>[s*(.47-.47*t),.018+.861*t],1,.011);
    spline(t=>[s*(.312-.158*sin(PI*t)-.312*t),.018+.867*t],11,.009);
    spline(t=>[s*.344*sin(PI*t),.018+.861*t],15,.0064)
   }
   orbit(0,.517,.121,10)
  }else if(pattern===2){ // Bronze fan in the refectory vaults
   const fan=(a,t)=>[sin(a)*.463*t,.019+.878*t*cos(a)];
   for(let i=-4;i<=4;i++){
    let a=i*PI/10;
    spline(t=>fan(a,.095+.905*t),1,.0066)
   }
   spline(t=>fan(PI*(t-.5),1),30,.013);
   spline(t=>fan(PI*(t-.5),.912),26,.0052);
   spline(t=>fan(PI*(t-.5),.417),20,.0078);
   orbit(0,.11,.091,14)
  }else if(pattern===3){ // A weathered quatrefoil
   orbit(0,0,.483,28);orbit(0,0,.43,24);
   for(let j=0;j<4;j++){
    const a=j*PI*.5,co=cos(a),si=sin(a);
    orbit(.222*co,.222*si,.205,14);
    spline(t=>[.488*t*co,.488*t*si],1,.011)
   }
  }else if(pattern===4){ // Paired shoots, secured to the springing of the arch
   for(let j of [-1,1]){
    spline(t=>[j*.289*sin(t*PI*2.26+.306)*(1-.75*t*t),.016+.884*t],17,.013);
    spline(t=>[j*(.408+.103*sin(PI*t*1.741)-.408*t*t),.018+.892*t],14,.009);
    for(let h of [.209,.451])spline(t=>[j*(.32-.32*t+.109*sin(PI*t)),h+.237*t],9,.008)
   }
  }else if(pattern===5){ // School of science, inclined orbits
   for(let j of [-1,1]){
    spline(t=>[j*.498*(1-t),.018+.427*t],1,.011);
    spline(t=>[j*.471*(1-t*t),.018+.89*t],12,.0084);
    spline(t=>[.359*sin(t*TAU)+.116*cos(t*TAU),.455+j*(.337*sin(t*TAU)-.181*cos(t*TAU))],34,.011)
   }
   orbit(0,.455,.192,19);
   spline(t=>[0,.017+.895*t],1,.01)
  }else if(pattern===6){ // Autumn court, a trefoil between two lancets
   for(let s of [-1,1]){
    arc(.248*s,.018,.427,.533);
    spline(t=>[s*(.456*(1-t*t)),.023+.887*t],13,.012);
    spline(t=>[s*(.168*sin(PI*t)),.019+.508*t],12,.007);
    orbit(s*.116,.575,.112,19)
   }
   orbit(0,.763,.116,19);
   spline(t=>[0,.018+.636*t],1,.011)
  }else if(pattern===7){ // An eight-pointed star
   orbit(0,0,.486,34);
   orbit(0,0,.161,18);
   spline(t=>{
    const a=t*TAU,r=.351+.131*cos(8*a);
    return [r*cos(a),r*sin(a)]
   },16,.018);
   for(let i=0;i<8;i++){
    let a=(i+.5)*PI*.25;
    spline(t=>[t*.485*cos(a),t*.485*sin(a)],1,.009)
   }
  }else if(pattern===8){ // A rose on roundels
   orbit(0,0,.491,31);
   for(let i=0;i<5;i++){
    const a=i*TAU/5;
    orbit(.276*sin(a),.276*cos(a),.2,14)
   }
   orbit(0,0,.169,17)
  }else{ // Brass celestial seals
   orbit(0,0,.486,31);
   for(let sign of [-1,1])spline(t=>[.318*sin(t*TAU)+.131*cos(t*TAU),sign*(.341*sin(t*TAU)-.141*cos(t*TAU))],23,.013);
   orbit(0,0,.112,11);
   spline(t=>[0,.968*t-.484],1,.014)
  }
  return polygonGeo(p,ix,uv)
 })
}
function sealCarving(id){
 return [7,8,3,9,7,8,9,3,8,7][id]||3
}
function chapelGrille(x,y,z,w,h,id,pattern){
 const [iron,cap,trim,,gem]=guild[id];
 // A double reveal bridges each bay. Both ends turn back into the columns.
 const foot=y+h*.018,edge=w*.536,top=y+h*(pattern===0?.938:pattern===2?.896:.89);
 box(x,foot-.062,z-.091,w*1.171,.19,.281,iron,29);
 box(x,foot+.039,z-.015,w*1.163,.049,.201,trim,39);
 for(let s of [-1,1]){
  box(x+s*edge,foot-.053,z-.271,.233,.292,.693,cap,29);
  line([x+s*edge,foot-.091,z-.071],[x+s*.392*w,foot-.521,z-.331],.062,.048,iron,29)
 }
 box(x,top+.094,z-.182,.118,.284,.491,cap,29);
 relief(x,y,z,w,h,.092,cap,39,leadwork(pattern));
 // The hanging drop is attached to a round boss with a polished edge.
 const y0=y+h*(pattern===2?.11:pattern===1?.517:pattern===5?.455:pattern===6?.763:.714);
 const r=min(w,h)*(pattern===2?.071:pattern===1?.109:.09);
 if(pattern!==4&&r>.13){
  cyl(x,y0,z-.061,r,.125,iron,'metal',12,1,0,PI/2);
  relief(x,y0,z+.043,r*1.82,r*1.82,.087,trim,39,leadwork(sealCarving(id)));
  quill(x,y0-r*.37,z+.164,r*.47,r*.89,r*.21,gem,0,.045,0,2,32);
 }
}
function hangingReliquary(x,y,z,h,id,s){
 const [iron,cap,trim,flag,gem,tone]=guild[id];
 const a=h/5.65;
 // Fenestrated lamps and the long tails of a heraldic shrine.
 frame(x,z,0,()=>{
  for(let j of [-1,1]){
   const X=.583*j*a;
   box(X,.188*a,0,.151*a,3.361*a,.215*a,iron,29);
   box(X,.147*a,.116*a,.073*a,3.382*a,.082*a,trim,39);
   quill(X,1.674*a,0,.361*a,1.475*a,.26*a,cap,-.076*j);
   quill(X,-1.473*a,.041*a,.316*a,1.224*a,.191*a,cap,PI+.094*j);
   for(let t of [.442,.818]){
    line([j*.216*a,.41*a,.089*a],[X,1.671*a*t,-.049*a],.131*a,.098*a,trim,29);
    line([j*.185*a,-.361*a,.089*a],[X,-1.762*a*t,-.043*a],.116*a,.078*a,cap,29)
   }
  }
  quill(0,-1.55*a,0,.49*a,3.42*a,.433*a,tone,.008,.128,0,1);
  quill(0,-1.023*a,.278*a,.28*a,2.411*a,.119*a,tint(gem,.672),.017,.02,0,2,32);
  for(let j of [-1,1]){
   quill(.622*j*a,.18*a,.164*a,.327*a,1.018*a,.073*a,trim,-.589*j,.007,0,2);
   quill(.481*j*a,-1.783*a,.133*a,.288*a,1.243*a,.181*a,cap,.227*j,.06,0,1)
  }
  cyl(0,0,.41*a,.793*a,.19*a,iron,'metal',12,1,0,PI/2);
  relief(0,0,.546*a,1.583*a,1.583*a,.136*a,trim,39,leadwork(sealCarving(id)));
  quill(0,-.336*a,.725*a,.3*a,.679*a,.224*a,gem,0,0,0,1,32);
  if(s)glow(0,0,.91*a,2.83*a,gem,.26)
 },y)
}
function mantleFront(b,w,side,options,n,off){
 if(w<7.66||options.passage)return;
 const house=b.kind==='college',lab=b.kind==='lab',dorm=b.kind==='flat',
  food=b.kind==='food',villa=b.kind==='villa',id=sealIndex(b),H=b.H,
  [iron,cap,trim,flag,gem,tone]=guild[id],front=options.front,
  prominent=house||lab||food,span=(w-.92)/n;
 const old=random;random=rng(markSeed(b,1601+round(31*originX+17*originZ)));
 const pattern=food?2:lab?([1,5,4,6][b.school]):house?[2,4,6,1][id]:dorm&&b.id[0]==='F'?1:0;
 if(w>12&&!villa)near(154,()=>{
  for(let i=0;i<n;i++){
   const x=span*((i+.5)-n*.5),z=off+.577;
   const above=front&&abs(x)-span*.49<3.77||options.end&&abs(x)-span*.49<2.644;
   if((lab||house||dorm||food||i%2===0)&&!above){
    const top=min(b.y[lab?1:house?2:dorm?3:1]-.563,H-.72);
    const h=min(span*.724,top*.89,(house||dorm)?top-b.y[1]-.23:top);
    if(h>1.61&&!(house&&id===1&&i%2===0))
     chapelGrille(x,top-h,z,span*.847,h*.962,id,pattern);
   }
   if(H>10.28&&(i%2===0||prominent)){
    const rise=min(H*.365,span*(dorm?.704:.577));
    const X=span*(i-n*.5),v=H-.59;
    if(!(above&&H<13.8)&&!(house&&id===0))
     chapelGrille(x,v-rise,z-.096,span*.91,rise,id,pattern);
    if(i>0&&abs(X)>3.51&&(prominent||i%3===2)){
     const h=min(5.884,H*.292);
     hangingReliquary(X,H-.48*h,off+.648,h,id,false)
    }
   }
   if(dorm&&!options.end&&i%2===0){
    const v=b.y[6]-.3;
    for(let s of [-1,1]){
     const X=x+s*span*.417;
     quill(X,v-2.1,z,.541,4.176,.288,trim,-.142*s,.12);
     line([X,v-.018,z-.19],[x+s*.352*span,b.y[10],z-.19],.12,.128,cap,39)
    }
    if(!above&&i%4!==0){
     const X=x+.131*span;
     pennant(X,b.y[10]-.23,z+.298,2.91,13.7,flag,2);
     hangingReliquary(X,b.y[10]-1.664,z+.482,4.26,id,false)
    }
   }
  }
 });
 if(front&&w>12.5){
  const y=min(b.y[1]-.42,3.83);
  const r=min(4.49,w*.318),u=min(H-y+.72,house?6.02:4.784);
  if(u>2.2)near(116,()=>{
   for(let s of [-1,1]){
    quill(s*r*.971,y-.173,3.881,.611,2.313,.27,iron,-s*.054,.089,0,1);
    const X=s*r*.757;
    line([X,y-.061,3.432],[X,y-.994,3.432],.03,.025,cap,29);
    cyl(X,y-1.093,3.432,.105,.426,gem,'lit',7,.731);
    for(let q of [-1,1])cyl(X,y-1.093+.223*q,3.432,.18,.167,cap,29,8,1+.444*q);
    quill(X,y-1.162,3.432,.162,.661,.079,trim,PI);
   }
   // The gallery of moulded foliage spans the canopy, above the playable opening.
   for(let i=-3;i<=3;i++){
    const X=i*(2*r/7);
    relief(X,y+.062,3.995,.846*r/3,.798,.066,i%2?cap:trim,39,leadwork(sealCarving(id)))
   }
  });
  if((dorm||lab||house)&&H>16.11)near(198,()=>{
   const h=min(H*.397,11.37);
   const X=0,v=y+u+.144;
   const top=min(H-1.87,v+h);
   for(let s of [-1,1]){
    const last=s*3.041;
    quill(s*.144,v-.32,off+1.176,1.01,h*.833,.373,iron,-s*.267,.014,0,2);
    quill(s*.288,v+.381,off+1.487,.467,h*.749,.276,trim,-s*.296,.042,0,2);
    line([s*.468,v+.562,off+1.14],[last,top,off+.46],.117,.15,cap,39);
    const flagH=min(13.,H-5.314);
    pennant(s*4.96,H-.55,off+1.04,1.76,flagH*.893,flag,s<0?0:1);
   }
   const dia=min(h*.517,4.356);
   cyl(0,v+h*.59,off+.869,dia*.521,.185,iron,29,24,.917,0,PI/2);
   relief(X,v+h*.59,off+1.141,dia,dia,.219,trim,39,leadwork(sealCarving(id)));
   hangingReliquary(0,v+h*.59,off+1.326,min(h*.569,4.12),id,true)
  })
 }
 if((house||lab||dorm||food)&&w>17.1&&(!options.end||w>29)&&H>7.2){
  near(154,()=>{
   const count=front&&w>30?2:1;
   for(let j=0;j<count;j++){
    const s=j===0?1:-1,start=w*(count===2?.37:rd(.31,.419))*s;
    if(options.end&&abs(start)<5)continue;
    const base=H*rd(.106,.273),top=H+rd(.11,.631),parts=clamp(round((top-base)*1.381),14,53);
    let X=start,z=off+.391,P=[X,top,z],c=tint(gem,.942);
    for(let i=1;i<=parts;i++){
     const t=i/parts;
     X=clamp(X+rd(-.451,.51)-s*.078,-.48*w,.48*w);
     if(front||options.end)X=s*max(4.964,abs(X));
     const y=mix(top,base,t)+rd(-.139,.133);
     const Q=[X,y,z+.083*sin(i*.671)],r=rd(.088,.168)*(1.-t*.53);
     line(P,Q,r*1.512,r*.596,iron,29);
     if(i%8!==7)line([P[0],P[1],P[2]+.079],[X,y,Q[2]+.079],r*.53,r*.33,c,40);
     if(i%6===4)for(let k of [1,-1]){
      const u=rd(.241,.615)*k;
      line(Q,[X+u,y-.237,Q[2]],.036,.03,c,40);
      line([X+u,y-.237,Q[2]],[X+u*1.37,y-.861,Q[2]+.049],.021,.028,c,40)
     }
     if(i%7===4)quill(X,y,Q[2]-.16,rd(.231,.617),rd(.6,1.67),.268,cap,rd(-.53,.512),.238,.18,1,32);
     if(i%11===7&&prominent)glow(X,y,Q[2]+.178,2.77,c,.12);
     P=Q
    }
   }
  })
 }
 if(villa&&front)near(94,()=>{
  for(let s of [-1,1]){
   const x=(w*.5-1.231)*s;
   hangingReliquary(x,4.54,off+.68,3.73,id,false)
  }
 });
 random=old
}


// ---- 05-veranda.js ----
// A walkable loggia at the return of each residence. The floor starts at
// the mullion, not inside the occupied bedroom. Each landing has its own
// hinged leaves and is kept at exactly the same height as its corridor.
function veranda(b,x,z){
 const id=b.index,[iron,cap,trim,cloth,gem,tone]=guild[id];
 const old=random;random=rng(markSeed(b,5768));
 const length=15.812,w=6.32,n=4,pitch=length/n;
 frame(x,z,0,()=>{
  for(let k=0;k<=b.n;k++){
   const y=b.y[k],deckH=k===0?.041:.034;
   floorPart(length*.5,0,length,w,y+deckH-.034,.298,k===b.n?tone:0x8d8174);
   deck(length*.5,0,length,w,y);
   if(k===b.n)break;
   const h=b.y[k+1]-y;
   frame(0,0,PI/2,()=>{
    permanentGate(0,0,0,2.556,2.592,b.id+'.loggia.'+k);
    for(let j of [-1,1]){
     faceWall(j*2.219,0,0,1.888,h,0,0x3c4b52,25,.196);
     box(1.382*j,1.311,.15,.186,2.641,.51,cap,29);
     box(1.379*j,1.321,.431,.044,2.411,.056,trim,29);
     box(j*2.815,h*.5,.18,.387,h,.606,iron,29)
    }
    faceWall(0,0,0,2.559,h-2.58,2.58,tone);
    box(0,2.711,.482,3.068,.191,1.029,cap,29);
    box(0,2.602,.827,2.706,.061,.071,0xffca79,'lit')
   },y);
   for(let t of [-1,1]){
    const hFacing=t*w*.5;
    frame(length*.5,hFacing,t>0?0:PI,()=>{
     box(0,.045,.047,length,.353,.414,tone);
     box(0,-.102,.248,length,.084,.096,trim,29);
     for(let j=0;j<=n;j++){
      const X=(j-n*.5)*pitch;
      box(X,h*.5,-.092,.292,h,.549,iron,29);
      box(X,h*.5,.179,.106,h,.12,trim,29);
      for(let Y of [.173,.857,h-1.059,h-.399])box(X,Y,-.034,.457,.092,.611,cap,29);
      if(j===n)continue;
      const u=X+pitch*.5;
      vaultRib(u,h-1.128,.197,pitch-.083,.987,.397,cap,id===3?1:3);
      if(k===0&&j%2===1){
       quill(u,h-.386,.302,.297,1.127,.197,gem,PI,0,0,0,'lit');
       glow(u,h-1.081,.442,2.927,gem,.238)
      }
      if(!k)continue;
      box(u,.571,-.123,pitch-.24,.841,.113,0x474949,'glass');
      box(u,1.036,-.063,pitch-.213,.106,.194,trim,29);
      near(141,()=>{
       for(let q=1;q<6;q++)box(X+pitch*q/6,.603,.018,.042,.799,.072,cap,29);
       quill(u,.212,.07,.312,.747,.117,trim,0,.026,0,2)
      })
     }
     if(k)block(0,-.077,length,.174,0,.955,0,'rail')
    },y)
   }
   for(let u=1;u<=n;u++)for(let t of [-1,1])block(pitch*u,t*(w*.5-.091),.298,.54,y,y+h);
   frame(length,0,PI/2,()=>{
    box(0,.074,.019,w,.326,.389,tone);
    vaultRib(0,h-1.86,.165,w,1.743,.451,cap,id===3?1:0);
    if(k){
     for(let q of [-1,1]){
      const L=k===3?1.96:3.104;
      box((w/2-L/2)*q,.623,.007,L,.891,.19,0x4e5259,'glass');
      box((w/2-L/2)*q,1.105,.067,L,.083,.27,trim,29);
      block((w/2-L/2)*q,0,L,.207,0,.934,0,'rail')
     }
    }
    if(k===1||k===4)pennant(-.927,h-.383,.619,1.436,4.446,cloth,k+id)
   },y)
  }
  for(let t of [-1,1]){
   let Z=t*3.088;
   box(length*.5,b.H+.227,Z,length+.516,.658,.382,tone);
   box(length*.5,b.H+.521,Z,length+.75,.118,.512,trim,29);
   block(length*.5,Z,length,.355,b.H,b.H+.54,0,'rail');
   for(let j=0;j<5;j++){
    const a=j*pitch;
    box(a,b.H+.603,Z,.713,1.318,.713,iron,29);
    quill(a,b.H+1.196,Z,.426,1.127,.174,cap,.02*t,.167*t);
    if(j===3)bossSeal(a,b.H-2.289,Z+t*.324,.586,id)
   }
  }
  for(let X of [4.54,11.63]){
   box(X,b.H+.351,1.232,2.91,.681,.794,iron);
   bush(X,1.176,1.31,id===1?0x3e6133:id===2?0x74291d:0x896f42,b.H+.669);
   block(X,1.232,2.92,.795,b.H,b.H+.667,0,'rail')
  }
 });random=old
}
function orchardRoof(b){
 const id=b.index,[iron,cap,trim,flag,gem,tone]=guild[id],H=b.H,W=b.w,D=b.d;
 const old=random;random=rng(markSeed(b,24327));
 const tile=(x,z,w,h)=>{
  frame(x,z,0,()=>{
   near(219,()=>{
    for(let i of [-1,1]){
     box(i*(w*.5-1.267),H+.066,0,.127,.064,h-.7,cap,29);
     box(0,H+.062,i*(h*.5-1.21),w-1.332,.06,.158,cap,29)
    }
   });
   for(let j of [-1,1]){
    let X=j*(w*.5-2.11);
    for(let Z of [h*.379,-h*.356]){
     // Leave the parapet breaches clear.
     box(X,H+.424,Z,1.681,.814,1.383,iron);
     block(X,Z,1.675,1.38,H,H+.818,0,'rail');
     box(X,H+.78,Z,1.841,.174,1.521,trim,29);
     if(choose(.536))brazier(X,H+1.019,Z,.892,id,false);
     else quill(X,H+.869,Z,.748,rd(1.56,3.462),.294,cap,j*.086,.091)
    }
   }
   near(241,()=>{
    for(let j=0;j<32;j++){
     let X=rd(-.46,.46)*w,Z=rd(-.45,.45)*h;
     if(abs(x+X)<5.4&&abs(z+Z)<8.733)continue;
     let r=rd(.061,.289);
     oval(X,H+r*.176,Z,r*1.47,r*.651,r,choose(.33)?0x514540:0x7b7260,'stone',rd(.1,4.33),rd(-.31,.27),.206,1)
    }
   })
  })
 };
 tile(0,0,W,D);
 for(let u of b.wings){
  const z=D*.5+u.len*.5;
  tile(u.x,z,u.width,u.len);
  frame(u.x,z,0,()=>{
   let l=min(10,u.len*.62);
   for(let s of [-1,1]){
    let x=3.57*s,Z=-l*.312;
    box(x,H+.331,Z,1.492,.674,l*.712,iron);
    block(x,Z,1.466,l*.707,H,H+.659,0,'rail');
    for(let j=0;j<4;j++){
     bush(x,Z-.239*l+.151*l*j,1.561,pick([tone,0x413b2e,0x765438]),H+.67);
     tuft(x+.416*s,Z-.239*l+.151*l*j,1.26,0x6c653a,false,H+.64)
    }
    for(let q of [-1,1]){
     const Z=q*l*.421;
     box(x,H+1.45,Z,.17,2.842,.186,cap,29);
     block(x,Z,.178,.188,H,H+2.822);
     line([x,H+2.85,Z],[0,H+3.769,Z],.138,.176,cap,29)
    }
    box(x,H+2.806,0,.244,.236,l*.866,cap,29)
   }
   for(let j=-3;j<=3;j++){
    const a=j*.932,y=H+3.719-abs(a)*.265;
    box(a,y,0,.353,.105,l*.889,iron,29)
   }
   if(id===1)for(let j=0;j<4;j++){
    const q=rd(-1.8,2.68);
    quill(-.82,H+.02,q,.987,rd(3.34,6.11),.41,gem,.146*j,.13*q,0,1,32)
   }
   if(id===3||id===0){
    rod([-3.42,H+2.801,0],[-2.431,H+5.182,.212],.05,trim);
    pennant(-1.917,H+4.81,.264,1.095,1.876,flag,id)
   }
  })
 }
 random=old
}


// ---- 05-wreath.js ----
// Broken courts. Building ornament never participates in a portal test:
// keep the interactive threshold clear even when the neighbouring bay broke.
function markSeed(b,extra=0){
 let n=(extra+9254)|0;for(let a of b.id)n=(Math.imul(n,71)+a.charCodeAt(0))>>>0;
 return n
}
function throughWall(b,w,side,options){
 if(w<5.71||options.passage)return;
 const restore=random;
 random=rng(markSeed(b,round(w*17+originX*81+originZ*13+side)));
 const id=sealIndex(b),[iron,cap,trim,flag,gem,tone]=guild[id],H=b.H,
    dorm=b.kind==='flat',house=b.kind==='college',faculty=b.kind==='lab',
    villa=b.kind==='villa',special=house||faculty||b.kind==='food',
    blank=options.end&&!house&&(faculty||dorm),
    door=options.front,crystalBlue=id===3||id===9,olive=id===1||id===5;
 // The pitch references vertical mullions, not the uniform 3D foundation grid.
 const n=max(1,round(w/(villa?5.54:house?8.31:dorm?12.07:9.54))),span=w/n;
 const off=house?1.23:blank?.66:dorm?1.67:faculty?1.16:.786;
 const style=id===3?1:id===2||id===7?2:id===1||id===5?3:0;
 const root=id===1;
 const pin=(i)=>-.5*w+(w-.92)*i/n+.46;
 const bayPeak=min(H*.58,span*(id===2?.91:id===3?.86:.634));
 const hang=(x,y,d,w,h,j=0)=>{
  box(x,y,d,w+.44,.093,.107,cap,29);
  pennant(x,y-.03,d+.05,w,h,flag,j%3)
 };
 const frontOpen=(door||options.end&&(faculty||house));
 const sealY=H-min(bayPeak*.81,3.496);
 // Inter-faculty bridges occupy the entire 4.1 m slot at the centre of a return.
 const free=x=>frontOpen&&abs(x)<(door?4.34:2.8);
 let outline=house?1:dorm?1.3:villa?.62:1,baseWidth=.95*outline;
 for(let i=0;i<=n;i++){
  const x=pin(i),last=i===n,pole=off+.222,
        corner=!i||last,broken=!corner&&i%4===3&&w>23,
        link=free(x),bottom=link?min(H-.2,4.52):.008,hh=H-bottom;
  if(link&&(!door||hh<1.7))continue;
  const shade=corner||!broken?cap:tone,scale=corner?1.44:broken?.71:1;
  const W=scale*baseWidth;
  box(x,bottom+hh*.5,off*.648,W*.834,hh,off*1.08,tone);
  box(x,bottom+hh*.5,off+.034,W*.494,hh,.459,iron,29);
  if(!link&&corner){
   box(x,1.016,off*.78,W*1.061,2.01,off*1.43,iron);
   box(x,2.07,off*.861,W*1.152,.231,off*1.39,cap,29);
   const v=min(3.17,H*.411);
   line([x,.24,off*1.47+.32],[x,v,off*.982],W*.584,.46,tone,'stone')
  }
  // Tonal mass at distance, chiselled rim and channel on approach.
  near(198,()=>{
   for(let s of [-1,1]){
    const u=x+s*W*.306;
    box(u,bottom+hh*.5,pole,W*.124,hh,.196,shade,29);
    if(!broken&&i%3!==2)box(u+s*.031,bottom+hh*.504,pole+.112,.034,hh*.992,.035,trim,29)
   }
   for(let k=0;k<b.n;k+=dorm?3:2){
    const y=b.y[k]+.26;
    if(y<bottom||broken&&k>1)continue;
    box(x,y,pole-.113,W*.971,.137,.709,cap,29);
    box(x,y+.098,pole-.096,W*.816,.055,.591,trim,29)
   }
   if(!link){
    box(x,.17,pole-.076,W*1.176,.339,.891,iron);
    box(x,.381,pole-.013,W*1.01,.073,.819,cap,29);
    if(!broken&&(!dorm||i%2===0)&&!villa){
     let h0=min(hh*.35,corner?2.03:1.74);
     quill(x,1.05,pole+.067,W*.29,h0,.149,cap,0,.02,0,0);
     box(x,1.36+h0*.27,pole+.229,.033,h0*.53,.036,gem,'lit')
    }
   }
   box(x,H-.259,pole-.079,W*1.14,.515,.627,iron,29);
   box(x,H+.079,pole-.11,W*1.272,.142,.792,trim,29);
   if((corner||i%2===0)&&w>8.5&&!broken&&!villa){
    let scale=corner?2.12:1.51;
    if(house&&id===2)scale*=1.42;
    quill(x,H+.087,pole-.239,W*.739,scale,.439,cap,0,.073,0,1);
    quill(x,H+.087,pole+.131,W*.24,scale*.59,.153,trim,0,.17)
   }
  });
  if(!link&&(corner||i%2===0)&&!villa&&!blank){
   const y=corner?2.18:1.428,z=pole+(corner?.67:.36);
   near(112,()=>{
    line([x,y-.569,pole-.061],[x,y,z],.132,.158,cap,29);
    box(x,y+.018,z,.612,.13,.542,iron,29);
    brazier(x,y+.173,z,.458,id,!dorm||door)
   })
  }
  if(last)continue;
  const next=pin(i+1),X=(x+next)*.5,V=next-x,out=off+.15,gate=free(X);
  const arcNow=!broken&&!root&&!villa;
  const brokenTop=!gate&&i%3===1;
  if(arcNow){
   const rise=bayPeak*(dorm?.91:.97),y=H-rise-.455;
   near(198,()=>{
    vaultRib(X,y,out,V,rise,.514,shade,style);
    vaultRib(X,y,out+.238,V-.332,rise*.889,.124,trim,style,true);
    if(special||dorm||blank){
     const h=min(H*.344,dorm?8.41:6.06),v=gate?max(3.65,H-h*.94):.512;
     if(!gate&&H>10.2){
      let k=faculty?1:dorm?3:house?2:1;
      const peak=b.y[k]-.161;
      vaultRib(X,peak-h*.81,out-.032,V,h*.81,.483,cap,style);
      vaultRib(X,peak-h*.81,out+.191,V-.33,h*.744,.139,tint(trim,.85),style,true)
     }
    }
    if(dorm&&!blank){
     for(let j of [6,10]){
      let rise=3.31;
      if(i%3===1&&j===10)continue;
      vaultRib(X,b.y[j]-rise-.23,out-.08,V-.05,rise,.372,cap,0);
      box(X,b.y[j]-.059,off-.32,V+.18,.197,1.08,iron,29)
     }
    }
   })
  }
  if(!brokenTop){
   box(X,H-.299,off*.55,V-.142,.527,off*.94,iron,29);
   box(X,H-.623,off*.79,V-.053,.099,off*.69,cap,29)
  }
  if((villa||id===0||id===2||id===6||id===7||dorm)&&!gate){
   if((i+id+side)%3!==0||blank){
    const wd=min(V*.6,dorm?3.77:villa?1.16:2.92),l=rd(.28,.8)*min(H,27.5);
    const v=X+V*(i%2===0?.194:-.194);
    near(198,()=>hang(v,H-.402,off+.61,wd,l,i));
   }
  }
  if(!gate&&w>=11&&(blank||i%3===0||house)&&!villa){
   const full=id===3||id===0||blank;
   if(full||faculty){
    near(198,()=>{
     const stop=H*(blank?.16:id===0?.38:id===3?.167:.27);
     for(let s of [-1,1]){
      const a=atan2((V-.29)*.5,H-stop)*s;
      const h=hypot((V-.29)*.5,H-stop);
      quill(X,stop,out+.367,(id===3?.213:.139)*V,h,.386,crystalBlue?tint(gem,.83):cap,-a,.002,0,0,crystalBlue?32:29);
      line([X,stop+.3,out+.665],[X+s*V*.468,H-.401,out+.415],.052,.038,crystalBlue?tint(gem,.83):trim,crystalBlue?'gem':29)
     }
     quill(X,stop-.6,out+.447,V*.103,min(6.9,H*.31),.481,trim,0,.072,0,0,crystalBlue?32:29)
    })
   }
  }
  if(!gate&&!villa&&(i%3===1||corner)&&!root){
   near(147,()=>{
    const a=rd(.41,1.14),l=min(H*.35,rd(1.39,6.91)),v=X+rd(-.26,.22)*V;
    for(let j=0;j<3;j++){
     const x=v+j*.216,p=out+rd(.151,.218),y=H-rd(.212,.592),z=l*rd(.53,1);
     const pts=[[x-.35,H+.37,.044],[x,y,p],[x-.273,y-z*.49,p+.201],[x+.19,y-z*.81,p+.198],[x+.144,y-z,p+.369]];
     for(let k=0;k<4;k++)line(pts[k],pts[k+1],a*.055,.061,iron,'metal');
     if(j===0)quill(x+.144,y-z-.63,p+.369,.134,.662,.088,gem,0,0,0,0,'gem')
    }
   })
  }
 }
 mantleFront(b,w,side,options,n,off);
 if(door&&w>7.2)thresholdCrest(b,w,id,off);
 if(house)seasonWall(b,w,side,options,n,off);
 random=restore
}



// ---- 06-doors.js ----
// The shell and stairs never unload. A room floor is generated deterministically
// when approached. Door state belongs to the room, independent of the render group.
const liveFloors=new Map(),doorLibrary=new Map(),openDoors=new Set();
let lastFocus=V(999,999,999),requestedFloor='',localLights=[],indoorNow=null;
function floorLabel(x,y,z,w,h,text,a=0,parent=target,fg='#ebd5a4',bg='#322c27'){
 const s={p:xyz(x,y,z),a:angle+a,w,h,text,sub:'',fg,bg,edge:true};
 const o=new T.Mesh(G('plane',()=>new T.PlaneGeometry()),signMat(s));
 o.position.copy(s.p);o.rotation.y=s.a;o.scale.set(w,h,1);parent.add(o);
 if(roomBatch)roomBatch.labels.push(o);
 return o
}
function doorModel(width,h,kind,side){
 const key=[width,h,kind,side].join('/');
 if(doorLibrary.has(key))return doorLibrary.get(key);
 let leaf=new T.Group(),outer=kind==='entry',lab=kind==='lab',small=kind==='bed';
 const c=outer?0x554336:small?0x816047:lab?0x576364:0x54372c;
 const surface=outer?'metal':lab?'metal':'wood';
 const pole=(x,y,z,w,H,d,C,M='metal',a=0)=>part(leaf,cube(),x*side,y,z,w,H,d,C,M,0,0,a);
 pole(width/2,h/2,0,width-.024,h-.032,.093,c,surface);
 for(let sign of [-1,1]){
  let v=sign*.057;
  for(let u of [.075,width-.075]){
   pole(u,h/2,v,.057,h-.109,.034,outer?brassB:tint(c,1.32),surface);
   pole(u,h*.5,v*1.37,.012,h-.166,.018,outer?brassA:0x825e3e)
  }
  for(let k of [.092,.826,h-.117])pole(width/2,k,v,width-.163,.059,.036,outer?brassB:tint(c,1.18),surface);
  pole(width/2,.44,v,width-.266,.575,.022,tint(c,.82),surface);
  pole(width/2,(h+.721)*.5,v,width-.27,h-1.113,.022,outer||lab?0x324446:tint(c,.85),outer||lab?'glass':surface);
  if(outer){
   if(h>4){
    const mx=width*.5;
    for(let n=-3;n<=3;n++){
     pole(mx+n*.348,2.413,v*1.662,.035,3.065,.038,brassB);
     pole(mx+n*.348,3.003,v*2.114,.029,1.662,.046,brassA,.36*n/3)
    }
    for(let y of [1.012,2.781,3.796])pole(mx,y,v*1.859,width-.273,.045,.052,brassA);
    for(let i=0;i<4;i++)part(leaf,hoop(.036,32),mx*side,2.863,v*2.16,.533-i*.083,.637-i*.09,.422,brassA,'metal');
    for(let a of [-1,1])pole(mx+a*.639,2.061,v*1.932,.035,2.45,.047,brassA,.397*a);
    pole(width-.187,1.777,.215*sign,.063,1.713,.076,brassA);
    pole(width-.187,2.591,.139*sign,.083,.096,.147,brassA);
   }
   for(let j=-1;j<=1;j++)pole(width/2+.225*j,(h+.738)/2,v*1.32,.019,h-1.056,.029,brassA);
   for(let k of [1.23,1.79,2.34])pole(width/2,k,v*1.36,width-.263,.027,.028,brassA);
   const x=width*.5*side;
   part(leaf,hoop(.039,32),x,1.78,v*1.49,.272,.272,.275,brassA,'metal');
   for(let a of [0,.84,-.84])part(leaf,hoop(.036,4),x,1.78,v*1.532,.096,.273,.092,brassA,'metal',0,0,a)
  }
  if(!outer){
   // Etched bronze pin and a chevron in the upper part of every moving leaf.
   const y=h*.701,u=width*.5;
   pole(u,y,v*1.322,.198,.198,.016,lab?0x1f3540:0x382721,'metal',PI*.25);
   for(let angle of [-.81,.81])pole(u,y,v*1.478,.02,.247,.012,lab?0xb2af8e:0xc89759,'metal',angle);
   pole(u,y,v*1.59,.067,.071,.023,lab?0x74b8b0:0xcd8e4d,'metal',PI*.25);
   for(let side of [-1,1]){
    pole(u,y+side*.216,v*1.37,.014,.154,.013,0xb58d57);
    pole(u+side*(width*.5-.182),h*.857,v*1.34,.043,.047,.029,brassA,'metal',.7854)
   }
  }
  if(!small){
   pole(width/2,.151,.071*sign,width-.131,.213,.029,0x84765d);
   for(let x of [.141,width-.14])for(let Y of [.15,.363,h-.212])
    shape(leaf,x*side,Y,.073*sign,.018,.017,.016,brassA,'metal')
  }
  pole(width-.194,1.052,.079*sign,.102,.301,.047,0x42382d);
  pole(width-.192,1.065,.136*sign,.052,.055,.113,0x977642);
  if(outer){
   pole(width-.186,1.25,.209*sign,.042,.618,.057,brassA);
   pole(width-.187,1.55,.14*sign,.061,.063,.122,brassA)
  }else pole(width-.259,1.081,.191*sign,.182,.046,.053,brassA)
 }
 for(let j of [.184,h*.5,h-.197])wrapPart(leaf,.02*side,j,0,.034,.157,.034,brassA,'metal',1);
 mergeRigid(leaf);
 const shared=leaf.children[0];doorLibrary.set(key,shared);
 return shared
}
const fixedEntry={group:surface,doors:[]},mainDoors=new Map();
function permanentGate(x,z,a,w,h,id){return addDoor(x,z,a,w,h,'entry',id,'',fixedEntry)}
function resetAllDoors(){
 openDoors.clear();
 for(let d of fixedEntry.doors){d.opening=false;d.value=0;rotateDoor(d)}
}
function addDoor(x,z,a,width,h,kind,id,tag='',slot=roomBatch){
 const main=kind==='entry',two=main||kind==='lab'&&width>1.9;
 const center=xyz(x,0,z),yaw=angle+a;
 const open=openDoors.has(id)?1:0;
 const door={x:center.x,z:center.z,floor:center.y,yaw,width,h,id,kind,tag,opening:!!open,value:open,leaves:[],pos:center,slot};
 frame(x,z,a,()=>{
  for(let s of [-1,1]){
   box(s*(width/2+.043),h/2,0,.086,h+.052,.224,main?bronze:0x4a3930,'metal');
   box(s*(width/2+.022),h/2,.116,.024,h,.026,0xaf8651,'metal')
  }
  box(0,h+.042,0,width+.174,.101,.222,0x544532,'metal');
  box(0,.028,0,width,.053,.25,brassB,'metal');
  if(tag){
   floorLabel(-width/2-.287,1.66,-.155,.411,.196,tag,PI,slot.group);
   box(-width/2-.287,1.66,-.114,.444,.237,.071,bronze,'metal')
  }
  for(let sign of two?[1,-1]:[1]){
   const len=two?width/2:width;
   let p=xyz(-width*sign*.5,.013,0),leaf=doorModel(len,h,kind,sign).clone();
   leaf.position.copy(p);leaf.userData.movable=true;slot.group.add(leaf);
   door.leaves.push({leaf,sign});
  }
  door.barrier=block(0,0,width,.133,0,h,0,'door');
  door.barrier.door=door
 });
 slot.doors.push(door);rotateDoor(door);return door
}
function rotateDoor(d){
 for(let v of d.leaves){
  const rad=(d.kind==='entry'?1:-1)*v.sign*(PI*.5+.043)*smooth(d.value);
  v.leaf.rotation.y=d.yaw+rad
 }
 d.barrier.closed=d.value<.73
}
function faceDoor(door,p){
 const dx=p.x-door.x,dz=p.z-door.z;
 return {u:dx*cos(door.yaw)-dz*sin(door.yaw),v:dx*sin(door.yaw)+dz*cos(door.yaw)}
}
function useDoor(d){
 if(!d)return;
 const v=faceDoor(d,player.pos);
 if(d.opening&&abs(v.v)<.458&&abs(v.u)<d.width/2+.2){toast('退开一步再关门');return}
 d.opening=!d.opening;
 if(d.opening)openDoors.add(d.id);else openDoors.delete(d.id);
 sound('doors');
 if(d.opening&&d.kind!=='entry'&&d.kind!=='bed'){
  save.rooms??={};save.rooms[d.id]=true
 }
}
function updateDoors(dt){
 for(const room of [fixedEntry,...liveFloors.values()])for(let d of room.doors){
  const next=d.opening?1:0;
  if(d.value===next)continue;
  let v=faceDoor(d,player.pos);
  if(!d.opening&&abs(v.v)<.427&&abs(v.u)<d.width*.5+.17&&abs(player.pos.y-d.floor)<1.51){
   d.opening=true;openDoors.add(d.id)
  }
  d.value=clamp(d.value+(d.opening?1:-1)*dt*(d.kind==='entry'?1.12:1.64));rotateDoor(d)
 }
}
function nearbyDoor(){
 const p=player.pos;
 let closest=null,best=2.54;
 for(let r of [fixedEntry,...liveFloors.values()])for(let d of r.doors){
  if(abs(p.y-d.floor)>1.15||abs(d.x-p.x)>3.1||abs(d.z-p.z)>3.1)continue;
  let q=faceDoor(d,p);
  if(abs(q.u)>d.width*.5+.396||abs(q.v)>(d.kind==='entry'?2.34:1.71))continue;
  let ahead=(d.x-p.x)*sin(player.yaw)-(d.z-p.z)*cos(player.yaw);
  let t=hypot(max(0,abs(q.u)-d.width*.37),q.v)+(ahead<-.19?.57:0)+(d.opening?.37:0);
  if(t<best){best=t;closest=d}
 }
 return closest
}
function liveDoors(){return [...fixedEntry.doors,...Array.from(liveFloors.values()).flatMap(s=>s.doors)]}
function removeSpace(slot){
 for(const o of slot.labels)releaseSign(o.material);
 for(let [array,obj] of slot.members){
  let i=array.indexOf(obj);if(i>=0)array.splice(i,1)
 }
 slot.group.traverse(o=>{if(o.isInstancedMesh&&o.userData.temporary){o.dispose();o.geometry.dispose()}});
 slot.group.removeFromParent();
 liveFloors.delete(slot.key)
}
function enterFloor(b,k,zoomed=true){
 const key=b.id+'/'+k;
 if(liveFloors.has(key))return;
 let g=new T.Group();world.add(g);
 let old=random,seed=77;
 for(let ch of key)seed=(Math.imul(seed,47)+ch.charCodeAt(0))>>>0;
 random=rng(seed);
 const slot=roomBatch={group:g,b,k,key,doors:[],lights:[],members:[],labels:[]};
 liveFloors.set(key,slot);
 inLayer(g,()=>onPlan(b,()=>{
  slot.landing=makeLanding(b,k,g);
  if(k===b.n||b.kind==='spire')return;
  const H=b.y[k+1]-b.y[k];
  frame(0,0,0,()=>{
   if(k<0)lowerRooms(b,H);
   else if(k===0&&isResidence(b))residenceGround(b,H);
   else if(b.suites.length){
    for(let suite of b.suites)frame(suite.x,suite.z,suite.a,()=>suiteModule(b,k,suite,H));
    landingRoom(b,k,H)
   }else civicRoom(b,k,H)
  },b.y[k])
 }));
 bake();roomBatch=null;random=old
}
function streamAt(p,force=false){
 indoorNow=buildingAt(p);
 for(let d of fixedEntry.doors){const v=p.distanceToSquared(d.pos)<168*168;for(let o of d.leaves)o.leaf.visible=v}
 if(!force&&lastFocus.distanceToSquared(p)<.86&&abs(p.y-lastFocus.y)<.28)return;
 lastFocus.copy(p);
 const need=new Set();
 for(let b of buildings){
  if(abs(b.x-p.x)>b.w+33||abs(b.z-p.z)>max(b.d,83)+24||!boundsB(b,p.x,p.z,23))continue;
  if(p.y< -1&&!b.basement)continue;
  if(p.y>b.H+7.5)continue;
  const k=floorHere(b,p.y);
  let ks=[k];
  let u=localAt(b,p.x,p.z);
  if(abs(u.x)<11&&abs(u.z)<10&&b.kind!=='spire'){
   if(k>b.basement*-1&&p.y-b.y[k]<1.77)ks.push(k-1);
   if(k<b.n&&b.y[k+1]-p.y<2.84)ks.push(k+1)
  }
  if(p.y<.77&&p.y>-.66&&k!==0)ks.push(0);
  for(let j of ks)if(j>=-Number(b.basement)&&j<=b.n){
   need.add(b.id+'/'+j);enterFloor(b,j)
  }
 }
 localLights=[];
 for(let [key,slot] of liveFloors){
  if(!need.has(key)){removeSpace(slot);continue}
  for(let l of slot.lights)if(abs(l.p.y-p.y-1.7)<4.22)localLights.push(l);
  for(let el of slot.labels)el.visible=el.position.distanceToSquared(p)<285
 }
 updateCars()
}



// ---- 07-atmosphere.js ----
// Rooms are independent, deterministic modules. Do not advance the exterior
// random stream or register a second collider for the instruments and linen.
function coverlet(x,z,w,d,c,phase){
 const wave=(phase+211)%3;
 const g=carvedShape('duvet'+wave,18,18,(t,u)=>{
  // the two outer strips turn down, the lower edge hangs over the footboard
  const q=u*2-1,edge=smooth((abs(q)-.768)/.232),end=smooth((t-.849)/.151);
  const cross=q+.132*sin(3.91*t+wave);
  const a=sin(22*t+cross*4.261+wave*2.02),b=sin(31*t-3.103*q+1.72*sin(q*4+wave));
  const tuck=.046*exp(-pow((t-.084)*13,2));
  const h=.042*pow(1-q*q,2)+(.016*a+.018*b+.008*cos(t*57+q*6))*(.7+.3*q)+tuck;
  const span=min(abs(q)*.653,.516)+.012*edge*sin(16*t+wave);
  return [Math.sign(q)*span,h-.257*edge-.219*end+.122*end*edge,
   .387-.969*min(t,.852)-.011*end+.008*sin(5*q+wave)*t]
 });
 relief(x,.671,z-d*.077,w,1,d,c,43,g);
 for(const s of [-1,1]){
  const X=x+s*w*.456,Z=z+.488*d;
  box(X,.675,Z,.056,.889,.085,0x44322a,'wood');
  box(X,1.072,Z,.086,.052,.106,0x865837,29);
  quill(X,1.095,Z,.091,.13,.072,0xbf894d);
  box(x+s*w*.209,.868,Z-.043,.037,.21,.024,0xa16e44,29,0,0,.826*s);
  box(x+s*w*.4,.356,z-.504*d,.082,.075,.021,0xc08a54,29,0,0,.785)
 }
 box(x,1.023,z+.49*d,w*.91,.041,.096,0x5a3826,'wood');
 box(x,.996,z+.464*d,w*.91,.009,.019,0xd2a869,29);
 // A soft, asymmetric pillow with pinched corners and a sewn perimeter.
 const pad=carvedShape('pillow',9,14,(t,u)=>{
  const a=u*2-1,b=t*2-1,k=(1-a*a)*(1-b*b);
  return [.405*a*(.94+.061*b*b),.062+.114*pow(max(0,k),.46)-.019*exp(-11*(a*a+b*b))+.009*cos(a*8+b*7),-.227*b]
 });
 box(x,.661,z+d*.386,w*.759,.097,.435,0x9f937c,'cloth');
 relief(x,.647,z+d*.386,w,1,1,0xd9cdb3,'cloth',pad,.071*cos(phase))
}
function lodgingDetails(bedX,bedZ,w,d,s,c,phase,compact){
 const key=(phase+103)%6,trim=key%2?0x987350:0xac9364;
 const iron=key%3===2?0x475158:0x493936;
 const hue=key%3?c:0x583136;
 // Deep rear panel on the headboard, small things left when the bells rang.
 frame(s*(w*.5-.133),bedZ,-s*PI*.5,()=>{
  const l=min(1.97,d*.525);
  box(0,1.05,-.014,l,.712,.067,iron,'wood');
  for(let i=0;i<4;i++){
   const x=l*((i+.5)*.25-.5);
   box(x,1.064,.021,l/4-.046,.546,.026,0x795841,'wood');
   box(x,1.098,.049,.089,.089,.032,trim,29,0,0,PI/4)
  }
  box(0,1.433,.014,l+.044,.048,.124,trim,29);
  if(key%3===0||key%3===1){
   box(.071,2.464,.072,.836,.074,.037,trim,29);
   pennant(.071,2.426,.072,.626,1.076,hue,key%3)
  }else{
   const clip=.398;
   box(0,1.977,.038,.823,.796,.033,0x493a30,'wood');
   box(0,1.977,.061,.754,.723,.026,0xb49c71,43);
   for(let a of [-1,1]){
    box(clip*a,1.977,.082,.019,.793,.022,trim,29);
    box(0,1.977+clip*a,.082,.814,.019,.022,trim,29)
   }
   for(let i=0;i<7;i++){
    const t=i*TAU/7;
    box(.236*sin(t),1.977+.236*cos(t),.084,.062,.062,.017,0x574933,29,0,0,t)
   }
  }
  for(let a of [-1,1]){
   const u=a*l*.417;
   box(u,1.949,.076,.043,1.097,.056,iron,29);
   quill(u,2.368,.084,.094,.226,.026,trim,a*.19);
   if(a<0&&key!==5){
    box(u,1.595,.16,.198,.036,.243,0x63422c,29);
    cyl(u,1.735,.189,.059,.27,key%2?0xffad59:0x65a6b4,40,8);
    for(let y of [1.649,1.858])cyl(u,y,.189,.079,.051,trim,29,8,1.13);
    for(let v of [-1,1])box(u+.049*v,1.746,.238,.012,.221,.014,iron,29);
    glow(u,1.772,.267,1.357,key%2?0xffaa65:0xa2d6e1,.263)
   }
  }
 });
 const width=min(1.29,w*.397),far=d*.5;
 if(compact){
  for(const a of [-1,1]){
   const g=carvedShape('drapery'+a,8,12,(t,u)=>{
    const q=sin(PI*t*.826);
    return [a*((.089+u*.66)*(1.-.69*q*q)+.081*(1-t)),.5-t,.046*cos(u*24.84+t*.31)+.022*sin(42*u)+.085*q]
   });
   relief(w*a*.48,1.689,far-.171,width,2.375,1,hue,43,g,PI);
   box(w*a*.48-a*.17*width,1.42,far-.308,width*.346,.061,.107,trim,29)
  }
  box(0,2.866,far-.19,w-.089,.062,.086,0xb28b52,29)
 }else if(width>.841){
  const x=-s*(w*.5-width*.58-.108);
  box(x,1.749,far-.274,width,.067,.322,0x6c4b32,'wood');
  for(let a of [-1,1])line([x+a*width*.372,1.42,far-.113],[x+a*width*.372,1.74,far-.42],.052,.044,trim,29);
  for(let j=0;j<5;j++){
   const h=.214+.092*abs(sin(j*8+phase));
   box(x-.235+.058*j,1.781+h/2,far-.319,.054,h,.158,[0x724736,hue,0x3c4b4e,iron,0xb58a59][j],'cloth',0,0,.042)
  }
  const u=x+width*.222;
  cyl(u,1.861,far-.303,.087,.179,trim,29,8,.758);
  quill(u,1.947,far-.303,.094,.228,.062,0x86b2a7,-.127,0,0,0,12)
 }
}
function carvedPassage(b,w,d,h,foyer,phase){
 const id=sealIndex(b),[iron,cap,trim,flag,gem,tone]=guild[id];
 const four=b.kind==='college';
 if(four){
  const mid=d*.5;
  for(const s of [-1,1]){
   const x=1.072*s;
   const l=(mid-1.486)*.5;
   for(let i=0;i<2;i++){
    let z=(i+.5)*mid;
    frame(x,z,s*PI*.5,()=>{
     if(h>2.687)vaultRib(0,2.21,-.129,1.29,min(.686,h-2.45),.114,cap,1);
     quill(0,2.184,-.172,.121,.319,.068,trim);
     for(let a of [-1,1]){
      box(.654*a,1.087,-.114,.077,2.166,.086,cap,29);
      for(let y of [.156,.642,2.148])box(.649*a,y,-.137,.128,.068,.094,trim,29)
     }
    });
    if(l>.31)for(let a of [-1,1]){
     const m=z+a*(.758+l*.5);
     box(x-s*.09,.481,m,.066,.843,l-.037,tone,'wood');
     box(x-s*.123,.872,m,.041,.04,l-.031,trim,29);
     box(x-s*.13,.478,m,.039,.543,l-.198,iron,29);
     box(x-s*.161,.483,m,.023,.13,.13,cap,29,0,PI/4)
    }
   }
   for(let i of [0,1]){
    let z=mid*(.125+i);
    box(x-s*.14,h-.411,z,.162,.66,.17,cap,29);
    line([x-s*.104,h-.68,z],[x*.416,h-.13,z],.072,.063,trim,29);
    if((s>0)===(i===0)){
     box(x-s*.175,1.827,z,.221,.099,.126,cap,29);
     cyl(x-s*.26,1.939,z,.061,.244,phase%3?0xffc684:gem,40,7);
     for(let y of [1.817,2.073])cyl(x-s*.26,y,z,.092,.049,cap,29,7);
     glow(x-s*.36,1.812,z,1.711,phase%3?0xffbe72:gem,.269)
    }
   }
  }
  const n=max(1,round((d-1.952)/2.364));
  for(let a=0;a<n;a++){
   const len=(d-1.95)/n;
   box(0,.044,1.161+(a+.5)*len,.917,.012,len-.002,tint(flag,.921),33,0)
  }
 }else{
  for(let s of [-1,1]){
   const x=s*w*.25;
   box(x,2.322,foyer-.106,1.327,.072,.092,cap,29);
   quill(x,2.291,foyer-.173,.157,min(.344,h-2.33),.087,trim);
   for(let a of [-1,1])box(x+.637*a,1.154,foyer-.094,.056,2.283,.071,cap,29)
  }
 }
}
function spectroscope(x,z,deskW,L,s,row,t,caseSide){
 const X=caseSide?x-deskW*.407*s:x-s*.085;
 const alloy=t%2?0xb08b64:0x9cb0a5;
 const light=t%2===0?0x68e6d3:t%3===0?0xffb857:0x87bcf6;
 const y=caseSide?1.48:1.638,Z=z+(caseSide?.155:0);
 const w=caseSide?.696:1.102,h=caseSide?.452:.591;
 for(const a of [-1,1]){
  box(X,y+h*.511*a,Z,.039,.034,w+.086,alloy,29);
  box(X,y,Z+w*.524*a,.039,h+.051,.029,alloy,29)
 }
 // Moulded bezel, heat vents and a bank of brass console keys.
 if(caseSide){
  for(let i=0;i<7;i++)box(x-s*.02,1.823,z-.202+i*.047,deskW*.528,.018,.018,0x222329,'metal');
  for(let a of [-1,1]){
   box(x,1.814,z+.16+a*.454,deskW*.756,.026,.064,alloy,29);
   box(x,1.441,z+.16+a*.503,deskW*.689,.043,.025,0x473b36,29)
  }
  box(x-deskW*.141*s,1.867,z+.444,deskW*.286,.069,.074,light,40)
 }else{
  for(let i=0;i<11;i++)for(let a=0;a<3;a++)
   box(x-s*(.302+.066*a),1.143,z-.314+i*.063,.052,.022,.051,(i+a+t)%9?0x6c6458:alloy,29);
  cyl(x-s*.306,1.133,z+.54,.077,.075,alloy,29,10,.81);
  box(x,1.106,z,.314,.061,.452,0x373839,29)
 }
 const end=z+L*.383;
 box(x,1.083,end,deskW*.539,.027,.296,0x49413d,29);
 for(let a of [-1,1]){
  cyl(x+a*deskW*.198,1.329,end,.018,.476,alloy,29,6);
  cyl(x+a*.102,1.304,z-L*.395,.044,.054,alloy,29,8)
 }
 box(x,1.561,end,deskW*.511,.049,.071,alloy,29);
 for(let i=-1;i<=1;i++){
  const xx=x+.093*i;
  cyl(xx,1.292,end,.036,.341,i===t%3-1?light:0x779298,i===t%3-1?40:12,8,.842);
  cyl(xx,1.474,end,.042,.064,0x735239,29,8)
 }
 if(s<0||row===0)glow(X-s*.285,y+.127,Z,2.12,light,.337)
}
function laboratoryOrbits(b,S,H,t){
 const w=S.w,d=S.d,id=sealIndex(b),[iron,cap,trim,flag,gem]=guild[id];
 if(d<5||H<3.172)return;
 const z=d-.612,y=min(H*.58,2.327);
 for(let s of [-1,1]){
  const x=s*(w/2-.351);
  for(let j=0;j<3;j++){
   const a=x-s*.091*j;
   box(a,H-.491,d/2,.051,.052,d-.298,j===2?trim:iron,29)
  }
  for(let i=0;i<8;i++){
   const point=u=>[s*(.533+(abs(x)-.533)*u),H-.43-.568*sin(PI*u)+.241*sin(u*PI*.67+t),z-.12-.317*u];
   rod(point(i/8),point((i+1)/8),.033,i%4?iron:trim,29,1,6)
  }
  box(x*.6,y,z,.067,1.754,.181,cap,29);
  quill(x*.6,y-.318,z-.171,.133,.862,.091,gem,.047*s,0,0,1,40);
  if(t%2)pennant(x*.75,H-.48,z+.033,min(.489,w*.101),H*.62,flag,1)
 }
 if(t%2){
  box(0,y,z,1.358,1.358,.094,iron,29,0,0,PI*.25);
  relief(0,y,z-.088,1.477,1.477,.039,trim,39,leadwork(8),PI);
  ring(0,y,z-.132,.453,.027,gem,40,0,0,0,18)
 }else{
  relief(0,2.337,z-.081,1.166,1.166,.042,trim,39,leadwork(id===7?9:7),PI)
 }
 glow(0,y,z-.731,3.417,gem,.615)
}
function lastSupper(t,j,k,side){
 const phase=abs(7*j+11*k+(side<0?2:5)+t*13);
 const tint=t===0?0x345d58:t===2?0x572823:0x66232a;
 const brass=0xac7951,dark=0x4c3832;
 for(const a of [-1,1]){
  box(0,.796,a*.728,3.281,.053,.056,dark,'wood');
  for(const s of [-1,1]){
   box(1.503*s,.854,a*.753,.094,.134,.032,brass,29);
   box(1.387*s,.854,a*.754,.051,.043,.021,brass,29,0,0,.772)
  }
  // A short beaker, inlaid handle and two mismatched pieces of cutlery.
  const X=a*1.32,Z=a*.269;
  if((phase+a)%4!==0){
   cyl(X,1.046,Z,.071,.181,phase%2?0x856049:0x7b8878,29,9,1.206);
   cyl(X,1.138,Z,.085,.017,brass,29,9);
   cyl(X,1.149,Z,.071,.008,0x37201b,'raw',9);
   ring(X+.086*a,1.058,Z,.048,.188,brass,29,0,0,0,9)
  }
  box(.543*a,1.031,.227*a,.019,.013,.464,brass,29,a*.142);
  box(.621*a,1.032,.191*a,.026,.013,.407,0x8a8277,'metal',a*.061);
  oval(.61*a,1.032,-.012*a,.04,.012,.061,0xafa796,'metal',0,0,0,0)
 }
 if(phase%6!==2){
  box(0,.966,0,.55,.02,1.532,tint,43);
  for(const a of [-1,1]){
   box(0,.78,a*.766,.549,.386,.018,tint,43);
   box(0,.601,a*.776,.554,.043,.018,brass,29)
  }
 }
 if(phase%5===1){
  box(0,1.004,0,.336,.054,.411,dark,'wood',.148);
  box(0,1.041,0,.303,.021,.374,0xb39169,'cloth',.148);
  box(.081,1.057,-.019,.029,.012,.376,0x831f1b,13,.148);
  return
 }
 const count=phase%4?1:3;
 cyl(0,1.004,0,.163,.047,brass,29,10,.821);
 for(let i=0;i<count;i++){
  let x=i===0?0:i===1?-.112:.112;
  const y=i?1.198:phase%3?1.236:1.437,len=.119+.173*abs(sin(phase*6.743+i));
  rod([0,1.029,0],[x,y,0],.025,brass,29,.731,7);
  cyl(x,y,0,.073,.057,brass,29,9,1.375);
  cyl(x,y+len/2,0,.042,len,0xd9b685,1,8,.887);
  if(phase%7!==3){
   quill(x,y+len,0,.053,.138,.061,t===0?0x9cebd7:0xffc572,.17*cos(j+i),0,0,0,45);
   if(i===0)glow(x,y+len+.129,0,2.068,t===0?0x72d7c5:0xffae57,.483)
  }
 }
}
function messPendant(x,z,H,id,phase){
 if(H<3.54||phase%3===1){roomLamp(x,z,H,0xffc484,1);return}
 const y=H-1.16,r=min(.824,(H-2.84)*.611);
 cyl(x,H-.411,z,.031,.657,0x3e3633,29,7);
 for(let i=0;i<6;i++){
  const a=TAU*i/6,u=x+r*sin(a),v=z+r*cos(a);
  rod([x,H-.491,z],[u,y,v],.023,0xb1844e,29,1,6);
  cyl(u,y+.083,v,.033,.159,0xe9cc9f,1,8);
  quill(u,y+.14,v,.066,.149,.052,0xfabe6b,.063*sin(phase+i),0,0,0,45)
 }
 ring(x,y,z,r,.043,0x805339,29,PI/2,0,0,22);
 ring(x,y-.044,z,r*.957,.016,0xe0ae64,29,PI/2,0,0,22);
 quill(x,y-.37,z,.131,.427,.106,guild[id][4],0,0,0,1,40);
 glow(x,y-.134,z,3.059,0xffbb66,.571)
}


// ---- 07-reliquary.js ----
// Apartment and institute halls. Everything in this file is batched with
// its storey and is disposed when the player leaves that floor.
function inwardArch(w,h,z,id,phase){
 const [iron,cap,trim,flag,gem]=guild[id];
 const a=h*.137+min(.83,h*.14),spr=max(2.049,h-.216-a);
 const wd=w-.318,rise=h-.253-spr;
 if(rise<.172)return;
 for(const s of [-1,1]){
  const x=s*wd*.5;
  box(x,spr*.5,z,.143,spr,.237,iron,29);
  box(x-s*.063,spr*.509,z+.031,.092,spr*.961,.086,cap,29);
  for(let y of [.218,.639,spr-.067]){
   box(x,y,z,.218,.122,.34,cap,29);
   box(x,y+.068,z,.211,.022,.372,trim,29)
  }
  if(phase%2){
   box(x-s*.165,1.67,z,.126,.428,.147,cap,29);
   box(x-s*.201,1.693,z,.132,.312,.149,phase%5?0xf7c782:gem,'lit');
   for(let a of [-1,1])box(x-s*.196,1.69+a*.161,z,.188,.069,.219,iron,29);
   quill(x-s*.216,1.874,z,.094,.181,.068,trim,s*.13)
  }
 }
 const arc=id===3?1:id===2?2:0;
 vaultRib(0,spr,z,wd,rise,.219,cap,arc);
 vaultRib(0,spr,z+.084,wd-.166,rise*.89,.106,trim,arc,true);
 if(phase%3!==1)quill(0,h-.827,z,.23,.632,.111,trim,0,.018,0,1);
 if(phase%2&&h>3.5)ring(0,h-.624,z+.037,.218,.057,trim,'metal',0,0,0,14)
}
function cloister(b,k,H){
 const w=b.w,r=b.hallHalf,id=sealIndex(b),[iron,cap,trim,flag,gem,tone]=guild[id];
 const n=b.suites.filter(s=>s.side<0&&s.sign>0).length;
 for(let s of [-1,1]){
  const q=s*(r-.228);
  box(0,H-.33,q,w-.288,.22,.136,iron,29);
  box(0,H-.452,q,w-.289,.047,.146,trim,29);
  box(0,H-.297,q+s*.117,w-.296,.354,.101,tone);
  box(0,.045,s*.729,w-.442,.013,.048,trim,29);
  box(0,.046,s*.612,w-.463,.014,.019,cap,29);
  const len=(w/2-b.C-.181);
  for(let j=0;j<n;j++){
   const x=s*(b.C+len*(j+.006)/n);
   if(j%2===1&&n>=6)continue;
   frame(x,0,-s*PI/2,()=>inwardArch(r*2,H,0,id,k+j+(s>0?1:0)));
   if((j+k)%3===1)glow(x,1.757,q*.681,1.757,gem,.384)
  }
 }
 for(let j=0;j<round(w/2.26);j++){
  const x=j*2.25-w*.5+1.23;
  if(abs(x)>w*.5-1.071)continue;
  box(x,.042,0,2.248,.008,1.491,tint(flag,.741+.234*abs(sin(j*.84))),33);
  if(!(j%4))for(let s of [-1,1])box(x+s*.94,.051,s*.457,.124,.013,.129,trim,'metal',PI/4)
 }
 for(let q of b.wings){
  let X=q.x-q.s*2.801,Z=b.d/2;
  for(let j=0;j<q.suites;j++){
   const z=Z+1.264+j*q.len/q.suites;
   inwardReturn(X,z,q,j,H,id)
  }
 }
 // The two facing sides are left open at a stair or lift.
 frame(0,stairZ+.284,0,()=>{
  for(let x of [stairX,carX]){
   box(x,H-.361,.083,3.933,.227,.293,cap,29);
   box(x,H-.516,.147,3.766,.082,.224,trim,29);
   for(let s of [-1,1]){
    box(x+1.867*s,1.179,.018,.098,2.366,.143,iron,29);
    box(x+1.867*s,1.67,.128,.035,.827,.046,gem,'lit')
   }
  }
 });
}
function inwardReturn(x,z,q,j,H,id){
 frame(x,z,0,()=>inwardArch(5.033,H,.036,id,j));
 for(let s of [-1,1])box(x+.937*s,.047,z+2.51,.044,.011,5,brassA,29)
}
function roomLivery(b,k,S,w,d,h,mainW,mainH){
 const id=sealIndex(b),[iron,cap,trim,flag,gem,tone]=guild[id],lab=S.bin==='lab',t=k*31+S.i*7+id;
 // Decorative edges run along the corridor side only, keeping a full clear door.
 const rise=min(.627,h-mainH-.144);
 if(rise>.142){
  vaultRib(0,mainH-.038,-.187,mainW+.337,rise,.196,cap,id===3?1:0);
  quill(0,mainH+.088,-.282,.184,rise*.826,.073,trim)
 }
 for(let s of [-1,1]){
  const x=s*(mainW/2+.112),bar=(w-mainW-.382)*.5,mid=s*(mainW*.5+.191+bar*.5);
  box(x,mainH*.505,-.117,.143,mainH,.119,cap,29);
  box(x+s*.059,mainH*.52,-.187,.028,mainH*.944,.024,trim,29);
  box(mid,.554,-.095,bar-.01,.871,.074,tone,'wood');
  box(mid,1.044,-.132,bar,.068,.101,cap,29);
  box(mid,1.091,-.128,bar,.014,.109,trim,29);
  const n=max(1,round(bar/1.29));
  for(let j=0;j<n;j++){
   const u=mid-bar*.5+bar*(j+.5)/n;
   box(u,.572,-.141,bar/n-.117,.695,.028,iron,29);
   box(u,.573,-.157,max(.08,bar/n-.165),.641,.027,tint(tone,1.14),'wood');
   box(u,.581,-.181,.11,.102,.026,cap,29,0,0,.7854);
   if((t+j+s)%7===1&&bar>1.2){
    box(u,1.824,-.113,.641,.894,.056,cap,'wood');
    box(u,1.824,-.146,.578,.833,.028,0xa49878,'cloth');
    for(let l=0;l<4;l++)box(u,1.766+l*.066,-.163,.284+.167*sin(l*7),.016,.009,iron,'raw');
    box(u+.142,1.564,-.168,.094,.092,.018,flag,'cloth',0,0,.17)
   }
  }
  if(s===1&&bar>.91){
   const u=x+.468;
   box(u,1.862,-.199,.143,.132,.283,cap,29);
   cyl(u,1.821,-.323,.104,.341,t%6===2?0x604633:t%4?0xffc484:gem,t%6===2?'metal':'lit',8);
   for(let a of [-1,1])cyl(u,1.816+a*.192,-.322,.144,.068,cap,29,8,1-a*.184);
   if(t%6!==2)glow(u,1.822,-.509,1.678,t%4?0xffbd72:gem,.271)
  }
  if(!lab&&d>7){
   box(.94*s,1.18,d-.94,.052,2.348,.073,cap,29);
   box(.947*s,1.72,d-.94,.047,.569,.090,trim,29)
  }
 }
 // Pin boards, moth-eaten badges and vine-like cords identify the suite.
 if(w>5.42&&h>3.18){
  let x=.5*w-.568;
  if(t%3!==1)pennant(x,h-.26,-.254,.738,1.431,flag,t%3,.036)
 }
 if(lab){
  for(let s of [-1,1]){
   const x=s*(w/2-.23);
   for(let i=0;i<2;i++)box(x-s*i*.133,h-.391,d*.5,.079,.115,d-.326,i?trim:iron,29);
   for(let z=1.21;z<d-1.39;z+=3.64){
    box(x,h*.52,z,.151,h*.9,.168,cap,29);
    line([x,h-1.25,z],[x*.63,h-.291,z],.074,.083,trim,29)
   }
  }
  if(d>5.1&&t%2===0){
   const z=d-.595;
   ring(0,2.337,z,.799,.053,cap,29,0,0,0,24);
   ring(0,2.337,z,.662,.021,gem,'lit',0,0,0,22);
   for(let q of [-1,1])quill(.091*q,1.695,z,.166,1.32,.148,trim,.268*q)
  }
 }
 if(!lab&&S.bin==='college')for(let i=0;i<4;i++){
  const z=.46+2.061*i;
  box(0,h-.141,z,2.161,.144,.148,cap,29);
  for(let s of [-1,1])line([1.044*s,h-.684,z],[s*.518,h-.156,z],.091,.104,trim,29)
 }
}



// ---- 07-residences.js ----
// Dormitory suites begin on 2F. Public arcades, room selection and collision
// all use the same building space, with local +Z pointing out the main door.
function isResidence(b){return b.kind==='flat'||b.kind==='college'}
function groundArcade(b,w,side,opts){
 const college=b.kind==='college',flat=b.kind==='flat';
 if(!isResidence(b))return false;
 if(college&&!(opts.front||opts.court)||flat&&!(opts.front||opts.back||opts.end&&side===1))return false;
 const h=b.y[1],id=sealIndex(b),[iron,cap,trim,cloth,gem,tone]=guild[id],W=w/2;
 const solid=(l,r)=>{
  if(r-l<.04)return;
  const x=(l+r)/2,L=r-l;
  block(x,0,L,.26,0,h);
  box(x,.32,0,L,.64,.371,tone);
  box(x,h*.5+.042,0,L,h-1.031,.167,0x354955,25);
  let n=ceilN(L/2.7);
  for(let j=0;j<=n;j++)box(l+j*L/n,h/2,.042,.096,h,.334,iron,29);
  box(x,.702,.103,L,.098,.297,cap,29)
 };
 const hollow=(l,r)=>{
  const n=max(1,round((r-l)/5.67)),step=(r-l)/n;
  for(let j=0;j<=n;j++){
   const u=l+j*step,x=clamp(u,-W+.172,W-.172);
   wall(x,h*.48,0,.394,h*.962,.474,0x615d57);
   near(98,()=>{
    for(let y of [.199,.53,h-1.091,h-.684]){
     box(x,y,0,.599,.126,.624,cap,29);
     box(x,y+.095,0,.564,.043,.589,trim,29)
    }
    for(let a of [-1,1])box(x,h*.48,.233*a,.143,h*.816,.027,iron,29);
    if(j<n){
     const X=u+step/2;
     vaultRib(X,h-1.29,.16,step-.232,.987,.335,cap,3);
     vaultRib(X,h-1.32,.347,step-.337,.899,.082,trim,3,true)
    }
   })
  }
 };
 if(opts.front){
  box(0,2.724+(h-2.724)/2,0,3.23,h-2.724,.25,0x354955,25);
  block(0,0,3.22,.25,2.724,h);
  solid(-1.61-(college?3.41:W-1.61),-1.61);solid(1.61,5.02);
  hollow(5.02,W);if(college)hollow(-W,-5.02)
 }else if(opts.back){
  hollow(-W,-5.02);solid(-5.02,W)
 }else hollow(-W,W);
 box(0,h-.242,.011,w,.486,.585,tone);
 box(0,h-.502,.069,w,.087,.674,iron,29);
 return true
}
// A curtained duty cot, open transaction window, cabinet and room keys.
// The reception lies to the left of the entry aisle. The car is straight ahead.
function dutyStation(b,H){
 const h=H-.231,z=b.d*.5-.418,front=-1.821,back=-7.373,start=z-4.626;
 const wood=0x574334;
 studWall((front+back)/2,start,front-back,.141,h,0x645649);
 studWall(back,z-2.35,.155,4.695,h,0x6f665e);
 studWall(front,start+.186,.178,.383,h);
 const doorZ=start+1.023;
 frame(front,doorZ,PI/2,()=>{
  addDoor(0,0,0,1.282,2.192,'keeper',b.id+'.warden');
  wall(0,(h+2.192)/2,0,1.292,h-2.192,.164,tint(wood,1.24))
 });
 const l=doorZ+.641,d=z+.293-l,mid=l+d/2;
 wall(front,.539,mid,.187,1.064,d,wood,'wood');
 wall(front,h-.664,mid,.182,1.328,d,0x755d49);
 box(front,1.09,mid,.749,.093,d+.05,0x957354,'wood');
 for(let j=0;j<=6;j++){
  if(j===2)continue;
  const v=l+d*j/6;
  box(front,1.751,v,.093,1.301,.068,bronze,29);
  if(j>3)box(front,1.76,v-d/12,.02,1.213,d/6-.071,0x355058,25)
 }
 for(let s of [0,.4])box(front,2.366-s,mid,.113,.049,d+.04,bronze,29);
 for(let i=0;i<4;i++)box(front+.047,1.143+i*.029,mid-.41,.37,.028,.269,i%2?wood:0x8b7251,'cloth',.274*i);
 ring(front+.13,1.283,mid-.391,.077,.055,brassA,29,PI*.5,0,0,16);
 for(let j=0;j<4;j++)box(front+.147+.036*j,1.287,mid-.379,.014,.015,.132,brassA,29,j*.447);
 // Slots and brass tags in the key cupboard behind the grille.
 box(-4.096,1.738,start+.103,2.218,1.049,.16,0x362e2b,'wood');
 for(let i=0;i<=8;i++)box(-5.19+i*.274,1.738,start+.204,.042,1.063,.14,wood,'wood');
 for(let j=0;j<=4;j++)box(-4.092,1.21+.261*j,start+.197,2.23,.042,.139,wood,'wood');
 for(let i=0;i<8;i++)for(let j=0;j<4;j++){
  if((i+j+b.index)%7===0)continue;
  let x=-5.06+.274*i,y=1.332+.261*j;
  box(x,y,start+.211,.091,.14,.012,j===1?0x99674a:0xc8b48f,'cloth',0,0,.149*sin(9.6*i+j));
  ring(x+.021,y+.041,start+.225,.036,.114,brassA,29,0,0,0,10)
 }
 bed(-6.552,z-1.66,.936,1.94,0x754336,b.index+2);
 studentDesk(-3.832,z-.517,1.906,true);
 for(let k=0;k<9;k++){
  const t=k/8;
  box(-5.694,2.09,z-.242-.182*k+.178*sin(t*PI),.087,2.939-.19*sin(3*k),.214,0x524d46,'cloth',.121*sin(k))
 }
 floorLabel(front+.131,2.629,mid-.121,1.228,.302,'宿 管 值 班',PI/2,roomBatch.group);
 roomLamp(-3.218,mid,h,0xe9a053,1);glow(front+.19,1.67,mid,3.859,0xfdad56,.677)
}
function laundryBay(b,H){
 const A=-b.w/2,back=-b.d/2+.702,n=clamp(floor((b.w*.5-7.23)/1.832),3,6);
 // Communal washers with glass drums, rubber seals, trays, and run-off pipes.
 for(let j=0;j<n;j++){
  const x=A+1.246+j*.967,c=j===1?0x5f625e:j%2?0x77695f:0x8b8779;
  wall(x,.666,back,.918,1.246,.941,c,29);
  box(x,1.111,back+.474,.847,.214,.047,oil,29);
  for(let k=0;k<3;k++)box(x+.219+.059*k,1.124,back+.512,.036,.035,.027,k===1&&j%3===1?0xc3472f:0xaba081,k===1?'lit':29);
  box(x-.201,1.112,back+.514,.313,.128,.052,c,29);
  ring(x,.578,back+.51,.331,.132,0x443733,29,0,0,0,26);
  ring(x,.578,back+.564,.286,.071,0x97918c,29,0,0,0,28);
  cyl(x,.578,back+.531,.289,.068,j===2?0x682e23:0x2b3535,25,25,1,0,PI/2);
  for(let k=0;k<4;k++)box(x,1.325+k*.064,back,.607,.057,.498,k%2?0x535659:c,'cloth',sin(j*11+k)*.34);
  for(let s of [-1,1])cyl(x+s*.129,2.48,back-.331,.046,H-1.541,bronze,29,7)
 }
 const lx=(A-7.59)/2;
 floorLabel(lx,2.58,back-.435,1.468,.31,'公 共 洗 衣',0,roomBatch.group);
 roomLamp(lx,back+1,H,0x8bceca);
 for(let s of [0,1]){
  const x=A+1.521+s*3.284,z=2.176;
  wall(x,.291,z,2.669,.509,1.094,0x44372e,'wood');
  box(x,.724,z+.463,2.672,.644,.21,0x374349,43,.0,.126);
  for(let j=0;j<3;j++){
   let u=x+(j-1)*.814;
   box(u,.598,z-.167,.783,.197,.872,0x41474a,43,.039*sin(j))
  }
  for(let i of [-1,1])box(x+1.26*i,.518,z,.147,.61,1.123,0x5e4942,43)
 }
 for(let i=0;i<max(2,floor((-A-8.37)/2.891));i++){
  const x=A+1.68+i*2.84;
  studentDesk(x,-2.756,1.879,i%3===1);
  if(i%2===0)votiveWheel(x,2.638,-2.577,.553,6)
 }
 for(let i=0;i<min(6,ceilN(-A/5));i++){
  let x=A+1.04+i*1.106;
  const z=b.d*.5-.962;
  wall(x,1.263,z,1.031,2.456,.613,woodTarnish(i),29);
  for(let j=0;j<6;j++)for(let s of [-1,1]){
   box(x+s*.228,.298+.386*j,z-.324,.417,.336,.024,0x685e50,29);
   box(x+s*.22,.36+.386*j,z-.341,.192,.036,.023,0xb3976c,29)
  }
 }
 floorLabel(A+2.29,2.788,b.d/2-1.237,1.76,.266,'生 活 公 共 区',PI,roomBatch.group);
 roomLamp(A+3.24,1.03,H,0x9fafa7,1)
}
function woodTarnish(i){return i%2?0x4a4741:0x504239}
function parkBeneath(b,H){
 const W=b.w/2,D=b.d/2,z=D-2.683;
 const n=floor((W-6.796)/.971);
 for(let dir of [-1,1]){
  const Z=dir*z;
  for(let i=0;i<n;i++){
   const x=6.752+i*.971;
   box(x-.441,.045,Z,.049,.007,2.757,0xbaa875,29);
   box(x,.047,Z-dir*1.338,.937,.009,.05,0x9e875e,29);
   for(let q of [-1,1]){
    const u=x+q*.085;
    rod([u,.076,Z+dir*.79],[u,.374,Z+dir*.983],.022,bronze,29);
    rod([u,.374,Z+dir*.983],[u,.069,Z+dir*1.168],.029,oil,29)
   }
   if(((i*5+(dir+1)*3+b.index)%9)>5)continue;
   block(x,Z,.489,1.796,0,1.081);
   contact(x,Z,.526,2.051,.821);
   bicycle(x,Z,dir*PI*.5+.181*sin(7.24*i+dir));
   if((i+dir+b.index)%3===1){
    box(x,.691,Z+.57*dir,.402,.224,.341,woodTarnish(i),29);
    for(let j=0;j<6;j++)box(x-.16+j*.065,.76,Z+.377*dir,.017,.21,.023,0x8c7d61,29)
   }
  }
  const rows=ceilN((W-6.46)/6.4);
  for(let k=0;k<rows;k++){
   let X=5.34+k*6.41;
   wall(X,(H-.181)/2,dir*(z-1.88),.534,H-.181,.567,0x6a6156);
   for(let m=0;m<4;m++)box(X,.207+m*.224,dir*(z-1.88),.576,.219,.618,m%2?0xa08043:0x383433,29);
   box(X,H-.457,0,.616,.41,b.d-.301,0x53504d);
   if(k===0&&dir>0)floorLabel(X-.311,2.238,dir*(z-1.88),1.197,.334,'架 空 车 库',-PI/2,roomBatch.group);
   if(k%2===0)roomLamp(X+2.741,dir*2.1,H,k%3===0?0x87b3b2:0xd79d6f)
  }
  for(let j=0;j<2;j++)box((5.12+W)/2,H-.711,dir*(1.64+.247*j),W-5.16,.173,.186,j?0x574339:0x53352e,29)
 }
 for(let x=7.48;x<W-1.62;x+=4.741){
  for(let s of [1,-1])box(x,.053,s*.262,1.133,.012,.106,0xb29154,29,-.532*s);
  if(x>10)contact(x-.65,1.814,3.21,.969,.568)
 }
}
function courtyardLevel(b,H){
 const [iron,cap,trim,cloth,gem,tone]=guild[b.index],D=b.d/2;
 const color=[0x92672f,0x577746,0x843938,0x4c687d][b.index];
 for(let s of [-1,1]){
  let w=b.wings[s===-1?0:1];
  for(let j=0;j<4;j++){
   const x=s*(9.117+j*7.394);
   for(let k of [-1,1]){
    const z=k*(D-3.214);
    wall(x,H*.46,z,.598,H*.921,.616,tone);
    for(let y of [.31,H-.655]){
     box(x,y,z,.824,.332,.844,cap,29);
     box(x,y+.204,z,.878,.071,.878,trim,29)
    }
    if(k<0){
     const X=x-s*2.43;
     bench(X,z,0);
     pennant(x,H-.858,z+.34,1.152,2.437,cloth,j%4);
     roomLamp(X,z+1.33,H,gem,1)
    }
   }
   box(x,H-.382,0,.732,.419,b.d-.121,tone);
   if(j<3){
    vaultRib(x+s*3.697,H-1.551,D-3.151,7.136,1.227,.54,cap,3);
    vaultRib(x+s*3.697,H-1.563,D-2.861,6.882,1.123,.114,trim,3,true)
   }
   if(j%2===0)votiveWheel(x,2.739,1.085,.692,b.index)
  }
  // The long side of the L is an open walk. Damage stays in peripheral beds.
  for(let m=0;m<w.len-1.11;m+=6.24){
   const z=D+m+.674,x=w.x+w.s*4.57;
   box(x,.274,z,3.107,.454,3.96,iron);
   block(x,z,3.12,3.9,0,.632);
   for(let j=0;j<6;j++){
    let u=x+rd(-1.27,1.27),v=z+rd(-1.45,1.45);
    if(b.index===1)bush(u,v,.64,color,.434);
    else if(b.index===3)crystal(u,.445,v,rd(.47,2.659),rd(.063,.263),gem,j,.235);
    else quill(u,.466,v,.59,rd(.49,1.886),.22,color,rd(-.75,.71),rd(-.55,.38),j,2)
   }
   if(m!==0)bench(w.x+1.737*w.s,z-.28,-w.s*PI/2);
   if(m+4.3<w.len)roomLamp(w.x-w.s*.832,z+2.419,H,gem,1)
  }
 }
 for(let j=0;j<12;j++){
  let x=rd(-34,34),z=rd(-7.08,7.51);
  for(let k=0;k<9;k++)box(x+rd(-1.19,1.19),.052+rd(0,.006),z+rd(-1.8,1.8),rd(.052,.181),.011,.228,color,43,rd(-3.14,3.14),.014)
 }
}
function residenceGround(b,H){
 H-=.04;
 if(b.kind==='college')courtyardLevel(b,H);
 else{dutyStation(b,H);laundryBay(b,H);parkBeneath(b,H)}
 const id=sealIndex(b),[iron,cap,trim,cloth,gem]=guild[id];
 for(let s of [-1,1]){
  box(1.481*s,.05,b.d*.256,.057,.01,b.d*.463,trim,29);
  for(let j=0;j<7;j++)box(s*1.198,.054,1.015+j*.775,.289,.014,.068,cap,29,-.61*s);
  box(s*2.46,H-.345,0,4.552,.182,.477,iron,29)
 }
 roomLamp(0,1.184,H,0xe7bb75,1);roomLamp(0,b.d*.5-2.293,H,gem);
 roomBatch.occupation=b.kind==='college'?'court':'residence'
}


// ---- 07-rooms.js ----
// In suite-local space +Z points into a room and 0 is its corridor threshold.
function studWall(x,z,w,d,H,c=0xa69e8e){
 if(w<.016||d<.016)return;
 wall(x,H/2,z,w,H,d,c,'stone');
 if(w>d){
  box(x,.141,z,w,.195,d+.046,0x615040,'wood');
  box(x,H-.347,z,w,.123,d+.092,0x93826c)
 }else{
  box(x,.141,z,w+.042,.195,d,0x615040,'wood');
  box(x,H-.345,z,w+.073,.117,d,0x93826c)
 }
}
function partition(w,H,doorW,doorH,c){
 let a=(w-doorW)/2;
 for(let s of [-1,1])studWall(s*(doorW+a)/2,0,a,.139,H,c);
 wall(0,(doorH+H)*.5,0,doorW,H-doorH,.137,c)
}
function roomLamp(x,z,y,c,kind=0){
 if(kind===0){
  box(x,y-.24,z,.217,.091,1.38,0x423b35,'metal');
  box(x,y-.303,z,.138,.067,1.251,c,'lit')
 }else{
  rod([x,y-.174,z],[x,y-.677,z],.018,0x42342e);
  cyl(x,y-.715,z,.269,.172,0x675037,'metal',12,.36);
  cyl(x,y-.83,z,.197,.061,c,'lit',12)
 }
 glow(x,y-(kind?1.45:.83),z,2.69,c,.447)
}
function bed(x,z,w,d,c,id){
 const wd=min(1.04,w),len=min(2.056,d);
 block(x,z,wd,len,0,.66);
 for(let i of [-1,1])for(let j of [-1,1])box(x+i*(wd/2-.053),.303,z+j*(len/2-.044),.086,.572,.086,0x674833,'wood');
 box(x,.34,z,wd,.176,len,0x8b6846,'wood');
 box(x,.686,z+len*.49,wd+.03,.699,.072,0x825b3c,'wood');
 box(x,.501,z,wd-.058,.216,len-.041,0xdacfb2,'cloth');
 coverlet(x,z,wd,len,c,id)
}
function booksOnTop(x,y,z,n,c=0x71442f){
 for(let i=0;i<n;i++){
  let h=rd(.183,.318),a=rd(-.058,.058);
  box(x+i*.061,y+h/2,z,.057,h,.151,pick([c,0x7d302b,0x384d52,0xa27748,0x77705d]),'cloth',0,0,a);
  if(i%3===0)box(x+i*.061,y+h*.7,z-.077,.054,.023,.009,0xdec08b,'metal')
 }
}
function studentDesk(x,z,w,fancy){
 block(x,z,w,.575,0,.82);
 box(x,.804,z,w,.08,.592,0xa5794c,'wood');
 for(let i of [-1,1])box(x+i*(w*.5-.045),.42,z,.072,.794,.53,0x5c493d,'wood');
 if(w>.98){
  box(x-.172,.856,z-.03,.488,.023,.326,0xe9dcb4,'cloth',-.229);
  for(let i=0;i<6;i++)for(let a of [-1,1])box(x-.172+a*.119+(i-2.5)*.0081,.871,z-.03+(i-2.5)*.036-.028*a,.122+.038*cos(i*5.27),.004,.007,0x715345,'raw',-.229);
  box(x,.779,z-.296,w,.023,.018,0xb3854c,29);
  for(let s of [-1,1])box(x+s*w*.438,.742,z-.29,.049,.086,.031,0xb58954,29,0,0,.32*s);
  box(x-.163,.868,z-.052,.013,.011,.316,0x51493b,'metal',-.229);
  booksOnTop(x+.132,.843,z+.146,5);
  if(fancy){
   cyl(x-.36,.876,z+.161,.098,.05,0x695137,'metal');
   rod([x-.361,.89,z+.161],[x-.319,1.3,z+.176],.021,bronze);
   cyl(x-.31,1.291,z+.16,.129,.133,0x7f5540,'metal',8,.56);
   cyl(x-.31,1.215,z+.16,.111,.031,0xffce74,'lit',10);
   glow(x-.31,1.178,z+.151,1.73,0xffbe67,.416)
  }
 }
 contact(x,z-.67,.457,.471,.671);
 frame(x,z-.663,-.089,()=>{
  box(0,.486,0,.439,.077,.438,0x674832,'wood');
  box(0,.534,-.005,.413,.046,.399,0x5e3526,43);
  box(0,.949,-.191,.446,.055,.057,0x785139,'wood');
  box(0,.619,-.191,.41,.044,.047,0x654936,'wood');
  for(let k of [-1,1]){
   for(let a of [-1,1]){
    box(k*.188,.244,a*.187,.048,.459,.05,0x604432,'wood',0,-.038*a,.063*k);
    box(k*.196,.073,a*.192,.057,.092,.057,0xaf8459,29)
   }
   box(k*.19,.749,-.191,.042,.467,.047,0x503528,'wood');
   box(k*.106,.782,-.194,.036,.328,.039,0x7c5437,'wood');
   box(k*.183,.973,-.191,.067,.054,.073,0xb99455,29)
  }
  box(0,.786,-.196,.082,.33,.044,0x704f39,'wood');
  box(0,.786,-.224,.061,.065,.018,brassA,29,0,0,PI/4);
  box(0,.202,-.185,.391,.042,.04,0x624125,'wood')
 })
}
function bedCell(w,d,s,c,phase,compact=false){
 // The unoccupied side of the bed provides the continuous clear aisle.
 let width=min(1.01,w*.401),bedX=s*(w/2-width*.5-.15),bedZ=min(.261*d,d/2-1.14);
 if(compact)bedZ=min(bedZ,d/2-1.26);
 bed(bedX,bedZ,width,2.11,c,phase);
 lodgingDetails(bedX,bedZ,w,d,s,c,phase,compact);
 const space=w-width-.272;
 if(space>1.1)studentDesk(-s*(w*.5-space*.45-.13),d/2-.48,min(1.39,space*.87),phase%4!==1);
 else{
  box(-s*(w/2-.182),1.311,d/2-.531,.25,.048,.87,0x845533,'wood');
  cyl(-s*(w/2-.16),1.45,d/2-.47,.076,.216,IVORY,'stone')
 }
 let X=s*(w/2-.381),Z=-d/2+.44;
 if(!compact&&w>2.73){
  wall(X,1.071,Z,.682,2.123,.586,0x735039,'wood');
  box(X,1.154,Z+.31,.063,1.943,.038,bronze,'metal');
  for(let u of [-1,1])box(X+u*.052,1.22,Z+.347,.027,.161,.05,0xb19668,'metal')
 }
 if(compact&&phase%3===0&&d>3.3){
  let x=-s*(w/2-.119);
  box(x,1.611,.244,.038,.749,.51,0x663d29,'wood');
  box(x+s*.024,1.604,.249,.018,.662,.449,0xc7ad79,'cloth');
  box(x+s*.041,1.721,.242,.018,.142,.332,0x754337,'cloth')
 }
}
function suiteModule(b,k,S,H){
 const w=S.w,d=S.d,h=H-.237,id=roomId(b,k,S.i),tag=id.split('-')[1];
 let wallColor=b.kind==='college'?tint([0x9c8d75,0x889784,0xa8887a,0x929ca4][b.index],.97):0xaa9e89;
 const lab=S.bin==='lab',four=S.bin==='college';
 const mainW=lab?min(2.13,w*.44):four?1.273:1.189,mainH=lab?2.53:2.248;
 roomLivery(b,k,S,w,d,h,mainW,mainH);
 partition(w,h,mainW,mainH,wallColor);addDoor(0,0,0,mainW,mainH,lab?'lab':'suite',id,tag);
 for(let s of [-1,1])studWall(s*(w*.5-.04),d/2,.081,d,h,wallColor);
 if(lab){labRoom(b,S,k,h);return}
 if(S.wing)studWall(0,d,w,.134,h,wallColor);
 const phase=k*23+S.i,linen=pick([0x8d9284,0x714442,0x425462,0x967352,0x465d58,0x746570]);
 roomLamp(0,d*.39,h,phase%4?0xefd1a1:0xb5dcd4);
 // Ginkgo inlay marks the threshold, a soft pool of light at the shared table.
 const tintC=four?b.hue:0x627470;
 box(0,.041,.653,mainW+.092,.024,.942,tint(tintC,.56),'cloth');
 if(four){
  const hall=1.072,wd=w*.5-hall,dd=d/2;
  carvedPassage(b,w,d,h,0,phase);
  for(let s of [-1,1]){
   let x=(hall+wd*.5)*s;
   studWall(x,dd,wd,.129,h,wallColor);
   for(let j=0;j<2;j++){
    const z=(j+.5)*dd;
    frame(s*hall,z,s*PI*.5,()=>{
     partition(dd,h,1.075,2.19,wallColor);
     let letter='ABCD'[j*2+(s>0?1:0)];
     addDoor(0,0,0,1.075,2.19,'bed',id+'.'+letter,letter)
    });
    frame(x,z,0,()=>bedCell(wd,dd,s,tint(linen,.91+.121*(j+s)),phase+j+(s>0?1:0)));
    box(x,h-.146,z,.416,.063,.372,phase%3!==j?0xffdcaa:0x66797d,'lit')
   }
  }
  studentDesk(0,d-.419,1.54,true);
  // Fallen books along one wall. Keep the centre free for the player.
  for(let j=0;j<4;j++)frame(.674+.149*sin(phase+j*3.66),d*.346+j*.343,rd(-.42,.57),()=>{
   const c=j%2?0x724735:0x362e2c;
   box(0,.079,0,.181,.064,.262,c,'cloth');
   box(.013,.078,0,.164,.043,.268,0xb89f78,'cloth');
   box(-.066,.115,.052,.046,.009,.061,0xba8649,29)
  });
  // Timber slats and changing curtains at the street-facing extremity.
  for(let i of [-1,1])for(let j=0;j<5;j++)box(i*(w/2-.225-j*.111),h*.53,d-.13+sin(j*4)*.074,.128,h*.796,.078,tint(linen,1.054+j*.045),'cloth',.29*i)
 }else{
  let foyer=min(1.817,d*.303),wd=w/2,dd=d-foyer;
  carvedPassage(b,w,d,h,foyer,phase);
  studWall(0,foyer+dd/2,.117,dd,h,wallColor);
  for(let s of [-1,1]){
   let x=s*w*.25;
   frame(x,foyer,0,()=>{
    partition(wd,h,1.05,2.17,wallColor);const code=s<0?'A':'B';
    addDoor(0,0,0,1.05,2.17,'bed',id+'.'+code,code)
   });
   frame(x,foyer+dd/2,0,()=>bedCell(wd,dd,s,tint(linen,s<0?1:.825),phase+s,true));
   box(x,h-.131,d-1.88,.326,.079,.345,phase%4===0?0x68574c:0xfce3b6,'lit')
  }
  if(w>5.2){box(w/2-.369,.539,foyer*.42,.49,.968,1.02,0x755039,'wood');cyl(w/2-.32,1.121,foyer*.71,.121,.198,IVORY,'stone')}
 }
}
function labRoom(b,S,k,H){
 const w=S.w,d=S.d,t=(S.i+k*3+(b.idx||0))%6;
 const glass=[0x547e8a,0x866143,0x785452,0x456456,0x586281,0x716c58][t];
 const accent=b.school==null?0xaf8055:academicColors[b.school];
 const shallow=d<7.7;
 const deskW=min(w*.266,1.52),rows=min(3,max(1,floor((d-1.37)/3.64)));
 for(let j=0;j<rows;j++){
  let z=min(d-1.424,2.18+j*((d-1.635)/rows));
  if(b.kind==='teaching'){
   for(let s of [-1,1])studentDesk(s*w*.253,z,deskW+.16,false);
   continue
  }
  for(let s of [-1,1]){
   let x=s*(w/2-deskW*.5-.173),L=min(2.567,(d-1.38)/rows*.93);
   block(x,z,deskW,L,0,1.34);
   box(x,.491,z,deskW-.08,.953,L-.08,0x6e7777,'metal');
   box(x,1.022,z,deskW,.096,L,0x303337,'stone');
   for(let a of [-1,1]){
    box(x-s*deskW*.49,.466,z+L*.231*a,.041,.759,L*.43,0x9b9c91,'metal');
    box(x-s*deskW*.512,.754,z+L*.231*a,.039,.036,.213,bronze,'metal')
   }
   if(t%3===0||s===-1){
    box(x,1.443,z+.16,deskW*.74,.751,.99,0xa4a69f,'metal');
    box(x-deskW*.39*s,1.479,z+.155,.034,.462,.688,glass,44);
    for(let j=0;j<3;j++)box(x-deskW*.42*s,1.188,z-.172+j*.136,.038,.037,.069,j===t%3?MINT:0xe4ae68,'lit');
   }else{
    box(x,1.376,z,.086,.516,.146,oil,'metal');
    box(x,1.636,z,.119,.676,1.211,0x232426,'metal');
    box(x-s*.062,1.638,z,.034,.589,1.097,glass,44);
    box(x-s*.391,1.108,z,.234,.056,.77,0x27282b,'metal')
   }
   spectroscope(x,z,deskW,L,s,j,t,t%3===0||s===-1);
   for(let u of [-1,1])cyl(x+u*.102,1.176,z-L*.395,.049,.221,t%2?0x8bb3a0:0xced7d7,'gem',8,.81)
  }
 }
 if(b.kind!=='teaching')laboratoryOrbits(b,S,H,t);
 roomLamp(0,d*.45,H,t===3?0xd9935a:0xc1d7dc);if(!shallow)roomLamp(0,d*.821,H,t===1?0xadceb7:0xefe8ce);
 if(t===0&&d>6.3){
  for(let i=0;i<6;i++)crystal(w*.393+rd(-.23,.104),.04,d-.995,rd(.459,H*.7),.123,0x98e8ef,i,.42)
 }
 if(t===1||t===4)for(let j=0;j<6;j++)box(rd(-.81,.89),.061+j*.004,rd(.99,d-.89),.24,.016,.284,0xe1d0ae,'cloth',rd(-1,1));
 box(w*.5-.122,H-.79,d*.5,.14,.209,d-.16,accent,'metal')
}
function landingRoom(b,k,H){
 cloister(b,k,H);
 const lab=b.suites[0]?.bin==='lab';
 for(let s of [-1,1]){
  let x=(b.C*.42)*s;
  if(k>0||k===0&&lab){
   if(k!==0){
    box(x,1.228,b.d/2-1.62,1.306,2.36,.692,0x716151,'wood');
    for(let i=0;i<5;i++)box(x,.342+i*.375,b.d/2-2.014,1.31,.072,.411,0x957350,'wood');
    for(let i=0;i<5;i++)booksOnTop(x-.578,.386+i*.375,b.d/2-2.054,12)
   }else box(x,1.386,b.d/2-1.872,.35,2.754,.328,limestone)
  }
  if(b.w>31){
   for(let j=0;j<floor(b.w/14);j++){
    const c=b.kind==='college'&&b.index===3?0xbbe4fc:0xffd598;
    const x=(4.77+j*6.636)*s;
    if(abs(x)>b.w/2-1)break;
    box(x,H-.49,0,2.15,.122,.244,oil,'metal');
    box(x,H-.576,0,1.931,.066,.164,(j+k)%7===4?0x47433c:c,'lit');
    if((j+k)%7!==4)glow(x,H-1.04,0,2.614,c,.435)
   }
  }
 }
 for(let q of [-1,1]){
  const w=b.hallHalf;
  box(0,.045,w*.764*q,b.w-.21,.016,.055,0x927451,'metal');
  if(lab)box(0,H-.494,w*.731*q,b.w-.21,.243,.134,b.hue,'metal')
 }
 if(b.wings.length){
  for(let e of b.wings){
   let x=e.x-e.s*3.35;
   for(let j=0;j<e.len-2.44;j+=5.87){
    let z=b.d*.5+3.03+j;
    if(z>b.d*.5+e.len-1)continue;
    roomLamp(x,z,H,k%2?0xffd39b:0xdab687);
    if((j+k)%3<1){
     box(x-e.s*2.38,.543,z,.646,.158,1.73,0x795035,'wood');
     for(let s of [-1,1])box(x-e.s*2.38,.226,z+s*.679,.43,.472,.078,INK,'metal')
    }
   }
  }
 }
 if(k===0&&b.w>27){
  let q=b.C-.972;
  box(q,1.026,b.d/2-2.66,1.34,1.912,.27,0x73543a,'wood');
  for(let j=0;j<6;j++)box(q+(j%3-1)*.368,1.072+.431*floor(j/3),b.d/2-2.814,.29,.337,.028,j%3?0xe1c89d:0x9c4939,'cloth',0,0,.044*j)
 }
 roomLamp(0,b.d*.235,H,0xffcf8c,1)
}



// ---- 08-chapter.js ----
// Dining hall, library, courtyard wings and basement thresholds.
function votiveWheel(x,y,z,r,id){
 const [iron,cap,trim,flag,gem]=guild[id];
 for(let w of [1,.91,.72])ring(x,y-(1-w)*.59,z,r*w,w===1?.044:.026,w===1?cap:trim,29,PI/2,0,0,32);
 for(let i=0;i<12;i++){
  let a=TAU*i/12,u=r*sin(a),v=r*cos(a);
  if(i%3===0)line([x+u,y,z+v],[x,y+.97*r,z],.037,.046,cap,29);
  const l=.181+.116*abs(cos(i*12.76));
  cyl(x+u,y+l*.5,z+v,.028,l,0xc79e64,'stone',6,.92);
  quill(x+u,y+l,z+v,.066,.143,.057,0xffbf63,.13*sin(i),0,0,0,'lit');
  if(i%2===1)quill(x+u,y-.42*r,z+v,.171*r,.42*r,.057*r,trim,0,0,a)
 }
 glow(x,y+.18,z,3.53*r,0xffab54,.61)
}
function hallDress(b,k,H){
 const id=sealIndex(b),[iron,cap,trim,flag,gem,tone]=guild[id],food=b.kind==='food'||b.id==='F17W';
 const library=b.kind==='library',oval=b.kind==='forum',gym=b.kind==='gym',villa=b.kind==='villa';
 const t=library?tierSpec(b,k):{x:0,z:0,w:b.w,d:b.d},
  w=t.w,d=t.d,z1=t.z+d/2,z0=t.z-d/2,tot=max(1,round(d/6.97));
 const scale=min(1,(H-2.74)*.766),radius=food?min(5.91,w*.186)-.471:min(w*.286,6.18);
 const within=(x,z)=>!oval||((x/(w*.5))**2+(z/(d*.5))**2)<.878;
 if(radius>3.6&&!gym&&!villa){
  for(let j=0;j<tot;j++){
   let z=z0+(j+.5)*(food?6.96:d/tot);
   if(z>z1-.47||!within(radius,z))continue;
   if(!library||z>2.62)inwardArch(radius*2+.316,H,z,id,j+1);
   for(let s of [-1,1]){
    let x=s*radius;
    if(library&&z<2.62)continue;
    if(!food||j>=floor(d/7))box(x,H*.5,z,.316,H,.397,tone);
    for(let q of [-1,1]){
     box(x+.172*q,H*.5,z+.154,.077,H,.112,cap,29);
     box(x+.139*q,H*.5,z-.195,.063,H,.05,trim,29)
    }
    for(let y of [.173,.466,1.07,H-.877,H-.413]){
     box(x,y,z,.656,.136,.636,cap,29);
     box(x,y+.093,z,.735,.064,.734,trim,29)
    }
    if((j+s+k+4)%3!==0){
     box(x+s*.51,H-.619,z,.969,.136,.11,trim,29);
     pennant(x+s*.592,H-.713,z,1.01,min(2.92,H-2.561),flag,(j+2)%3)
    }
   }
   if(z>2.79&&z<z1-1.7&&j%2===0){
    let r=min(1.256,(H-2.7)*.632);
    votiveWheel(0,H-r*1.069-.611,z,r,id)
   }
  }
  for(let s of [-1,1]){
   const x=radius*s;
   box(x,H-.427,t.z,.44,.334,d-.27,iron);
   box(x,H-.619,t.z,.234,.06,d-.27,cap,29);
   if(oval)continue;
   // A half-open book painted into the tiles leads from each entrance to the stairs.
   if(z1>4.6){
    const z=z1/2;
    box(s*1.191,.048,z,.076,.013,z1-.335,trim,29);
    for(let q=1.4;q<z1-1.397;q+=1.59)box(s*.983,.048,q,.35,.014,.057,trim,29,.58*s)
   }
  }
 }
 if(food||library){
  // Badly fractured mantel above the service counters.
  for(let s of [-1,1]){
   const cx=(.5*w+radius)*.5*s;
   if(!library){
    for(let i=0;i<max(1,floor(w*.038));i++){
     const x=cx+5.061*s*(i-1);
     if(abs(x)>w*.5-2.561)continue;
     vaultRib(x,2.784,z0+5.083,4.84,min(1.66,H-3.24),.174,cap,2);
     for(let k of [-1,1])box(x+2.42*k,1.69,z0+5.082,.153,2.646,.174,cap,29)
    }
   }
   let x=(.5*w-1.38)*s+t.x;
   if(k<=0||k%2===0)for(let j=0;j<5;j++){
    const z=t.z+d*(j*.143-.277);
    for(let a=0;a<5;a++){
     let dx=sin(a*1.62+j)*.711,p=[x+dx,H-.49,z+.43*a],v=[x-dx,H*.62,z-.047*a];
     line(p,v,.084,.174,darkBark,'bark');
     line(v,[x+dx*.572,H*.406,z+.54],.069,.09,darkBark,'bark')
    }
    if(j%2===0)crystal(x,H*.392,z+.57,.763,.085,gem,j,.242)
   }
  }
  if(z1>4.69)for(let j=0;j<19;j++){
   let x=sin(j*6.723)*radius*.765,z=2.717+(z1-3.519)*((j*19.381)%1);
   box(x,.064,z,.218,.01,.282,j%4?0xc3ad87:flag,'cloth',j*.69)
  }
 }else if(!oval){
  for(let s of [-1,1]){
   let z=z1-.33,x=s*min(3.47,w*.346);
   pennant(x,H-.377,z,w>19?1.368:.81,min(3.761,H-1.119),flag,k%3);
   if(gym||b.kind==='atrium'){
    for(let q=0;q<4;q++){
     let z=z0+(.15+.214*q)*d;
     frame(s*(w/2-.72),z,-s*PI/2,()=>{
      pennant(0,H-.48,.082,3.149,H*.673,flag,q%3);
      for(let a of [-1,1])box(1.811*a,H*.62,0,.143,H*.756,.281,cap,29)
     })
    }
   }
  }
 }
}



// ---- 08-public.js ----
function messRoom(b,k,H){
 const w=b.w,d=b.d;
 const mood=k<0?0x89bdb1:k===2?0xaf5040:k===1?0xe9b97e:0xffdfa3;
 // Two dining islands separated by a central aisle. Service passes behind.
 const dx=min(5.91,w*.186),cols=max(1,floor((w*.5-dx-2.49)/6.27)+1);
 const rows=max(1,floor((d-8.55)/4.24));
 for(let s of [-1,1]){
  const center=(w/2+dx)/2*s;
  diningTables(center,2.012,rows,cols,k+1);
  let width=w*.493-dx;
  box(center,1.018,-d*.5+4.449,width,.135,1.677,0xb49770,'wood');
  wall(center,.508,-d*.5+4.449,width,.948,1.59,0x715644,'wood');
  box(center,2.69,-d*.5+4.31,width,.481,1.291,0x624638,'wood');
  for(let j=0;j<width-1;j+=3.215){
   let x=center-width/2+1.282+j,z=-d/2+4.41;
   for(let u=0;u<3;u++){
    box(x+u*.41-.42,1.118,z,.374,.13,.611,0xb0aea4,'metal');
    oval(x+u*.41-.42,1.19,z,.164,.089,.283,pick([0x7f9047,0xad642d,0x886746,0x8e3630]),'cloth')
   }
   box(x+.769,1.761,z,.043,1.62,.067,brassA,'metal');
   box(x,2.31,z,1.813,.139,.369,mood,'lit');
   for(let j=0;j<5;j++)cyl(x-.88,1.12+j*.038,z+.482,.151,.039,0xe9dec6,'stone',10,1.24);
   box(x,.938,z-2.384,2.36,1.74,.914,0x68706e,'metal');
   if((j|0)%3!==2)glow(x,2.128,z+.67,3.004,mood,.48)
  }
  for(let j=0;j<rows;j+=2)for(let i=0;i<cols;i++){
   let x=center+(i-(cols-1)/2)*6.26,z=2.012+(j-(rows-1)*.5)*4.24;
   messPendant(x,z,H,sealIndex(b),i+j+(s<0?1:0)+k)
  }
  for(let j=-d/2+7.1;j<d/2-1.1;j+=6.39)box(s*(w/2-1.19),H-.5,j,.167,.129,4.27,mood,'lit')
 }
 for(let s of [-1,1])for(let i=0;i<floor(d/7);i++){
  let x=s*(dx-.471),z=(i+.5)*6.96-d/2;
  box(x,H/2,z,.329,H,.326,0x96755c);
  box(x,1.61,z+.21,.101,.968,.144,mood,'lit')
 }
 for(let i=0;i<12;i++){
  const x=pick([-1,1])*rd(2.7,w*.39),z=rd(.67,d/2-.75);
  cyl(x,.082,z,.187,.037,0xc8b69c,'stone',13,.897,rd(0,TAU),rd(0,.135));
  if(k>0)crystal(x,.074,z,rd(.149,.917),.047,k===2?0xb04137:0xf2aa5a,i,.57)
 }
 if(k===2){
  for(let i=0;i<42;i++){
   let x=rd(-w*.42,w*.42),z=rd(-d*.41,d*.42),y=rd(1.22,H-.594);
   cyl(x,y,z,.238,.053,0xae8e64,'metal',17,1.29,i,rd(-.67,.721))
  }
 }
}
function libraryRoom(b,k,H){
 const t=tierSpec(b,k),w=t.w,d=t.d;
 if(k===0||k>=5){
  for(let side of [-1,1]){
   for(let j=0;j<4;j++){
    let x=t.x+side*(w*.24),z=t.z+(j-1.52)*d*.216;
    if(abs(x)<7)x=side*7.55;
    frame(x,z,0,()=>{
     if(k)for(let q=-1;q<=1;q++)studentDesk(q*2.661,0,2.033,true);
     else{
      wall(0,.584,0,5.17,1.14,1.49,0x695445,'wood');
      for(let q=-2;q<=2;q++)box(q*.843,1.314,0,.533,.187,.506,q%2?0xad8c66:0x624e43,'metal');
      box(0,1.611,0,5.23,.877,1.552,0x5c6e72,'glass')
     }
     roomLamp(0,-1.41,H,k?0x82d8d6:0xffbf73,1)
    })
   }
  }
  return
 }
 // The lantern reading room uses continuous timber shelving around an oculus.
 let cx=t.x-w*.179,cz=t.z+d*.181;
 frame(cx,cz,0,()=>{
  for(let j=0;j<34;j++){
   if(j%8<2)continue;
   let a=j*TAU/34;
   frame(0,0,a,()=>{
    box(0,H*.411,9.72,1.827,H*.807,.532,0x775234,'wood');
    block(0,9.72,1.821,.571,0,H*.86);
    for(let u=0;u<7;u++){
     const y=.405+u*.439;
     box(0,y,9.286,1.877,.072,.438,0xb98652,'wood');
     box(0,y-.045,9.042,1.746,.038,.044,0xe5b36b,'lit');
     for(let i=0;i<8;i++)box(-.689+.195*i,y+.212,9.241,.169,.356,.278,pick([0x793f30,0xb59059,0x577179,0x744f3d,0x424d56]),'cloth')
    }
   })
  }
  for(let rad of [3,6.76,8.1]){
   ring(0,H-.24,0,rad,.009,0xffdcb3,'lit',PI/2,0,0,60);
   if(rad<7)ring(0,H-.411,0,rad+.05,.022,bronze,'metal')
  }
  for(let i=0;i<14;i++){
   let a=i*TAU/14;
   if(i%4===0)continue;
   frame(0,0,a,()=>{studentDesk(0,4.033,1.706,i%3===0);if(i%2)glow(0,2.73,4.01,2.513,0xffd490,.44)})
  }
  cyl(0,.478,0,2.19,.948,0xab8a63,'wood',48,1.07);
  block(0,0,3.45,3.45,0,.91);
  for(let i=0;i<67;i++)box(rd(-1.5,1.51),rd(1.127,H-.633),rd(-1.48,1.28),.244,.01,.305,0xdfcd9a,'cloth',rd(0,6.28),rd(-.734,.78),rd(-.998,.831))
 });
 for(let j=0;j<8;j++){
  let x=6.602+j*4.26;if(x>t.x+w*.5-1.91)break;
  for(let s of [-1,1])frame(x,t.z+s*d*.27,0,()=>{
   wall(0,1.38,0,.786,2.791,d*.339,0x5a3b26,'wood');
   for(let l=0;l<6;l++){
    const y=.373+l*.43;
    box(0,y,0,.966,.058,d*.339,0xb08a5c,'wood');
    for(let i=0;i<38;i++)box(0,y+.21,(i/38-.485)*d*.337,.879,rd(.284,.372),.582,pick([0x78483b,0x446168,0x967046,0x634939,0x475345]),'cloth')
   }
   if(j%2)roomLamp(1.811,0,H,0xefcb95)
  })
 }
}
function civicRoom(b,k,H){
 hallDress(b,k,H);
 if(b.oval){forumRoom(b,k,H);return}
 if(b.kind==='food'||b.id==='F17W'){messRoom(b,k,H);return}
 if(b.kind==='library'){libraryRoom(b,k,H);return}
 let w=b.w,d=b.d;
 if(b.kind==='gym'){
  for(let x of [-38,-7,29]){
   frame(x,8,0,()=>{
    pad(0,0,25,44,0x705038,'wood',0,.054);
    for(let s of [-1,1]){
     box(0,.087,s*19.21,21,.028,.096,IVORY,'stone');
     box(s*10.62,.086,0,.09,.024,38.54,IVORY,'stone');
     box(0,1.812,s*18.59,.137,3.59,.14,oil,'metal');
     box(0,3.294,s*17.46,2.09,1.27,.07,0xa0b2ae,'glass');
     ring(0,3.071,s*17.033,.32,.078,0xb05a32,'metal')
    }
    ring(0,.097,0,3.55,.014,IVORY,'stone')
   })
  }
 }
 for(let s of [-1,1]){
  for(let j=0;j<max(1,floor(w/18));j++){
   let x=s*(6.8+7.28*j);
   if(abs(x)>w*.5-1.58)continue;
   for(let k=0;k<max(1,floor(d/11));k++){
    let z=(k+.5)*d/max(1,floor(d/11))-d*.5;
    if(b.kind!=='gym'){
     wall(x,H*.5,z,.567,H,.578,0xb6aa96);
     if(k%2===0)studentDesk(x-s*1.899,z,1.626,true);
     if(b.kind==='club'){
      box(x-1.23,.844,z+2.15,1.55,.102,2.79,0x35545b,'stone');
      box(x-1.23,.982,z+2.15,1.66,.221,.024,0xa1a397,'metal')
     }
    }
    roomLamp(x-1.41*s,z+1.13,H,0xf7d5a2)
   }
  }
 }
 if(b.kind==='villa'){
  bed(-2.46,d*.5-1.82,1.62,2.16,0x745344,0);
  studentDesk(2.055,d*.5-1.25,1.718,true)
 }
 roomLamp(0,d*.18,H,0xefcca2,1);
 if(b.kind==='atrium'||b.kind==='forum'){
  for(let i=0;i<6;i++){
   const x=sin(i*PI/3)*7,z=cos(i*PI/3)*6+d*.226;
   cyl(x,.67,z,.486,1.34,0x9a704a,'metal',12,.82);
   crystal(x,1.32,z,rd(1.2,2.71),.28,i%2?0x88bac7:0xd48a4a,i,.093)
  }
 }
}
function lowerRooms(b,H){
 if(b.id==='C19'){hallDress(b,-1,H);messRoom(b,-1,H);return}
 const d=b.d,w=b.w;
 for(let s of [-1,1]){
  for(let x=7.14;x<w*.5-2.66;x+=6.19){
   const z=sin(x)*2.61;
   wall(x*s,1.74,-d/2+1.99,3.879,3.461,2.11,0x605247,'metal');
   for(let j of [-1,1])cyl(x*s+j*.813,1.611,-d/2+3.22,.396,2.813,0x7b6750,'metal',13);
   for(let j=0;j<4;j++)box(x*s-1.23+j*.81,2.173,-d/2+3.27,.136,.182,.36,j%3===0?0xe47642:0x8ca695,'lit');
   if(x<w*.5-5.2){
    for(let j=0;j<6;j++)box(x*s+rd(-1.82,1.84),.463+j*.16,d/2-1.276,.831,.829,1.16,0x734f2e,'wood',rd(-.21,.21))
   }
   roomLamp(x*s,1,4.5,0x94b3ad)
  }
  for(let x of [5.25,5.61,6.03])cyl(x*s,4.975,0,.156,d,bronze,'metal',9,1,0,PI*.5)
 }
 roomLamp(0,3.27,4.41,0xc59d6b);
 for(let j=0;j<8;j++)box(0,4.8,2.16+j*.784,3.619,.137,.144,0x54483b,'metal');
 if(b.id==='H5'){
  studentDesk(-6.71,4.56,2.63,true);
  for(let j=0;j<6;j++){
   box(-9.14,.28+j*.576,4.6,2.34,.069,.82,0x775135,'wood');
   for(let k=0;k<8;k++)cyl(-10.029+.238*k,.463+j*.576,4.62,.092,.274,k%2?0x94a279:0x856344,'metal',8,.86)
  }
 }
}



// ---- 09-academy.js ----
// The folded laboratory bar ends and the three-storey glass bridges are
// distinct from E10. At ground level the approach to the park stays open.
const labCross={E1:[1],E2:[-1,1],E3:[-1],E4:[1],E5:[1],E6:[-1],E7:[1],E8:[-1],E9:[1]};
const hallX=MX(1062),hallZ=MZ(439),arcStart=-2.338,arcEnd=1.605;
const annulusY=[0,7.2,12.4,17.6,22.8],arcR=137.1;
function isRing(x,z,tol=0){
 const a=atan2(x,z);
 return a>=arcStart&&a<=arcEnd&&abs(hypot(x,z)-arcR)<=14.29+tol
}
function bridgeGate(b,side){
 return globalAt(b,-b.joinSide*(b.w/2-3.67),side*b.d*.5)
}
function glassWalk(p,q,accent){
 const dx=q.x-p.x,dz=q.z-p.z,l=hypot(dx,dz),a=atan2(dx,dz),w=5.47;
 arcadeLink(p.x,p.z,q.x,q.z,w,annulusY.slice(1,4),false);
 frame((p.x+q.x)/2,(p.z+q.z)/2,a,()=>{
  const h=22.8-7.2;
  for(let s of [-1,1]){
   const x=w*.5*s;
   // Bracing is behind the outer shades. Leave long breaks in the glazing.
   for(let t=0;t<4;t++){
    line([x,7.2+h*(t%2),l*(t/4-.5)],[x,7.2+h*((t+1)%2),l*((t+1)/4-.5)],.35,.436,0xc6c9bd,'metal')
   }
   for(let i=1;i<4;i++){
    let y=annulusY[i];
    box(x,y+.29,0,.832,.93,l,pale);
    box(x,y+4.824,0,.81,.79,l,pale);
    block(x,0,.42,l,y-.21,y+.82,0,'rail');
    for(let t=0;t<3;t++){
     let z=l*(t-1)/3;
     if(!(t===1&&s===-1&&i===2)){
      box(x+.203*s,y+2.644,z,.126,3.72,l/3,0x486263,25);
      block(x+.203*s,z,.15,l/3,y+.76,y+4.51)
     }
    }
    for(let t=0;t<4;t++)box(x+.398*s,y+1.172+t*.974,0,.347,.077,l,0x3f4141,'metal')
   }
   const count=ceilN(l/2.847);
   for(let j=0;j<=count;j++)box(x+.178*s,15.13,(j/count-.5)*l,.151,h,.123,j%4===0?pale:oil,'metal');
   box(x,22.88,0,1.064,.62,l,0x786d5c,'metal');
   box(x+.459*s,7.212,0,.062,.186,l,accent,'metal')
  }
  for(let t=1;t<=3;t++)for(let j=-l/2+1;j<l/2-1;j+=4.3)box(0,annulusY[t]+4.74,j,2.37,.08,.19,0xf8d796,'lit');
  for(let j of [-1,1])box(j*2.02,6.875,0,.133,.146,l,0xe8cd90,'lit');
  box(0,22.9,0,6.09,.24,l,0xa5a097);deck(0,0,6.04,l,22.8);
  if(l>20){
   snare([[2.9,23,-.28*l],[3.2,19,-.26*l],[3.1,17,-.18*l],[3.31,14,.01*l],[3.3,11,.21*l],[3.8,7.66,.18*l],[3.45,4,.2*l]],.41,coal,true,3);
   fallingGarden(0,6.8,2,5,2.8,0x58593a)
  }
 })
}
function academicLinks(){
 for(let [a,s,c,v] of [['E1',1,'E2',-1],['E2',1,'E3',-1],['E4',1,'E5',1],['E6',-1,'E7',1],['E8',-1,'E9',1]]){
  const b=estate.get(a),j=estate.get(c);
  glassWalk(bridgeGate(b,s),bridgeGate(j,v),b.hue);
 }
 for(let b of buildings.filter(t=>t.kind==='lab')){
  let p=globalAt(b,b.joinSide*b.w*.5,0),a=atan2(p.x,p.z),r=hypot(p.x,p.z);
  const q=p.clone().multiplyScalar(137.89/r);
  b.mouth=a;
  if(r>139.31)arcadeLink(p.x,p.z,q.x,q.z,4.36,annulusY.slice(1,4),false);
  const [id,title,subject,,,rot0,c,object,tale]=labData[[9,10,11,1,0,5,6,3,4][b.idx]];
  onPlan(b,()=>{
   let s=b.suites[1];
   frame(s.x,s.z,s.a,()=>{
    let u=s.d*.72;
    note(id,object,0,u,tale,0,{cat:'实验记录',lab:b.id});
    if(b.idx===4)cluster(s.w*.221,s.d*.8,2.43,c)
   });
   if(b.idx===3)ember('lab','理学楼 · 值夜室',-4.719,5.72)
  })
 }
}
function ribbon(radius,width,y,thickness,shade,sub='stone',start=arcStart,end=arcEnd){
 const v=[],index=[],n=max(18,ceilN((end-start)*radius/2.43));
 for(let i=0;i<=n;i++){
  let a=mix(start,end,i/n);
  for(let j=0;j<4;j++){
   let r=radius+width*(j===0||j===3?-.5:.5);
   v.push(...xyz(r*sin(a),y+(j>1?-thickness:0),r*cos(a)).toArray())
  }
  if(i>0)for(let j=0;j<4;j++){
   const k=(i-1)*4+j,l=(i-1)*4+(j+1)%4;
   index.push(k,l,k+4,k+4,l,l+4)
  }
 }
 return solid(polygonGeo(v,index),shade,sub)
}
function academicRing(){
 academicLinks();
 const span=arcEnd-arcStart,count=94,u=span/count,ringTint=0xc2c3b6,fac=0x476465;
 // The 29 m band has a full-width promenade, deep soffits and a glazed
 // clerestory. Radial galleries open at laboratory junctions.
 for(let k=0;k<5;k++){
  let y=annulusY[k],roof=k===4;
  ribbon(arcR,28.72,y+.042,k?.389:.134,roof?0x9b9485:0xab9f8e,roof?'stone':'porcelain');
  for(let [r,s] of [[122.8,-1],[151.34,1]]){
   ribbon(r,roof?2.76:1.504,y+(k?.372:.065),k?.975:.17,ringTint);
   if(!k)continue;
   ribbon(r+s*(roof?1.387:.775),.098,y-.02,.067,roof?0xe5ca83:0x8f835e,roof?'lit':'metal');
   ribbon(r-1.44*s,.198,y-.49,.16,0x78674a,'metal')
  }
  if(!roof)for(let q of [-1,1])ribbon(arcR+q*3.51,.119,y+.054,.013,0x927655,'metal')
 }
 for(let i=0;i<count;i++){
  const a=arcStart+u*(i+.5),s=sin(a),c=cos(a);
  const angleToBar=min(...buildings.filter(b=>b.kind==='lab').map(b=>abs(wrap(b.mouth-a))));
  const atrium=abs(a)<.116||abs(a+.611)<.113||abs(a-1.082)<.115||abs(a+1.276)<.11||abs(a+1.907)<.101;
  const entrance=[0,-.611,-1.276,-1.907,1.082].findIndex(t=>abs(wrap(t-a))<u*.5);
  const broken=i===15||i===63||i===68||i===86;
  frame(0,0,a,()=>{
   for(let dir of [-1,1]){
    let r=dir<0?123.81:150.45,width=r*u+.021;
    let blocked=dir>0&&(angleToBar<.056||!!buildingAt(xz(r*s,r*c),2.3));
    let open=atrium||blocked||i%9===2||i%9===3;
    if(entrance>=0&&dir===-1){
     frame(0,r,PI,()=>{
      permanentGate(0,0,0,3.18,2.76,'E10.hall.'+entrance);
      for(let s of [-1,1])wall(s*(width/4+.798),1.418,0,width/2-1.59,2.836,.42,0x534738,25);
      wall(0,4.936,0,width,4.31,.311,0x716150,25);
      box(0,2.943,.46,4.47,.241,1.246,bronze,'metal');
      box(0,2.805,.991,4.317,.04,.106,0xeaba7e,'lit')
     })
    }
    if(!blocked&&!broken&&(dir<0||!open))colonnade(i,a,r,width,dir,open,entrance);
    if(!blocked&&(!open||dir<0)){
     let a0=dir<0?.72:-.63;
     for(let k=0;k<4;k++){
      const y=annulusY[k],h=annulusY[k+1]-y;
      if(k===0&&open||broken&&k===2)continue;
      if(k>0&&i%8===3){
       box(0,y+.384,r,width,.698,.47,0xc7bda7);
       block(0,r,width,.397,y,y+.739,0,'rail');
       continue
      }
      box(0,y+h/2,r,width,h-.593,.178,fac,25);
      block(0,r,width,.18,y,y+h);
      near(198,()=>{
       for(let u1 of [-.5,-.25,0,.25]){
        box(width*u1,y+h/2,r+.081*dir,.109,h-.36,.176,0x635d52,'metal')
       }
       box(0,y+h*.674,r+.097*dir,width,.086,.216,0x544d3f,'metal')
      })
     }
     if(!broken)for(let j=0;j<5;j++){
      let x=width*(j/5-.5),z=r+dir*1.093;
      box(x,14.984,z,.171,15.71,1.133,0xb6b4a8,'metal',a0);
      near(165,()=>box(x+.072,14.78,z+.41*dir,.079,15.79,.221,0x957554,'metal',a0))
     }
    }
    const r1=arcR+8.28*dir,px=r1*s,pz=r1*c;
    if(!blocked&&angleToBar>.04&&!buildingAt(xz(px,pz),.61)&&i%2===0){
     cyl(-width/2,11.4,r1,.549,22.78,0xc2b9a8,'stone',19);
     block(-width/2,r1,1.04,1.04,0,22.8);
     for(let k=0;k<4;k++){
      cyl(-width/2,annulusY[k]+.296,r1,.57,.53,0x86775d,'metal',17);
      box(0,annulusY[k+1]-.552,r1,width*2,.232,.211,0x56514c,'metal')
     }
    }
   }
   if(!atrium&&angleToBar>.075&&i%5===1){
    frame(0,129.26,0,()=>{
     bench(0,0);bush(2.35,.47,.74,0x586541);
     if(i%10===1){
      brokenPane(0,.07,-4.01,3.02,3.32,true);
      scatterField(0,-1.6,3.12,1.98,46)
     }
    })
   }
   for(let k=0;k<4;k++){
    let y=annulusY[k];
    box(0,annulusY[k+1]-.433,arcR,4.14,.106,.174,i%12===2?0x726353:0xf8dba3,i%12===2?'metal':'lit');
    if(k===0&&i%6===0)glow(0,4.63,arcR,6.92,0xffcf96,.43);
    if(!atrium&&angleToBar>.091&&k&&i%12===3){
     box(0,y+.44,arcR-5.34,3.398,.132,1.023,0x784e32,'wood');
     for(let t of [-1,1])box(t*1.538,y+.22,arcR-5.34,.143,.44,.87,0x6a513c,'metal')
    }
   }
   if(broken){
    fallingGarden(0,21.94,122.37,5.11,8.88,0x685738);
    snare([[-2,.04,121],[-1,2,122.33],[1,5,122.53],[-.21,8,122.29],[3,13.7,121.1],[2,18.11,121.42],[4.27,22.91,123.3]],.726,darkBark,true,5)
   }
  })
 }
 site('E10','E10　学术环',0,arcR,0,'','ring');
 ember('ring','学术环 · 一号厅',5.38,arcR-3.7);
 note('arc','南厅的钟声',-5.31,arcR,'圆弧将人声绕着整座庭院送回原处。对着水面喊过一次的名字，至今仍在另一个入口等候。');
 for(let q of [-1,1])near(160,()=>{
  for(let i=0;i<22;i++)box(q*(9.36+i*.186),2.746,arcR-5,.068,5.22,.154,0x846948,'metal',0,.061);
  for(let i=0;i<4;i++)cluster(q*(10+i*.76),arcR-4,rd(1.12,4.09),q===1?0xe6ab57:0x6cc5d8)
 })
}
function assemblyHall(){
 site('E0','E0　学术会堂',hallX,hallZ,27.4,'','auditorium');
 frame(hallX,hallZ,-.74,()=>{
  cyl(0,-.21,0,46.42,.506,0x918577,'tile',120);
  cyl(0,16.45,0,44.83,1.09,0xcfcdc4,'stone',120);
  for(let r of [44.55,42.53,31.93])ring(0,15.83,0,r,.004,0xcebf99,'metal',PI/2,0,0,120);
  cyl(4.39,19.49,-6.82,23.15,5.21,0xb2b3aa,'metal',84);
  for(let i=0;i<168;i++){
   const a=TAU*i/168;box(4.39+23.16*sin(a),19.37,-6.82+23.16*cos(a),.16,4.98,.131,0xb4b6b2,'metal',a)
  }
  for(let i=0;i<60;i++){
   const a=i/60*TAU;
   frame(0,0,a,()=>{
    const missing=i===32||i===33;
    if(i%15===0){
     hallArc(i);
     box(0,12.557,41.28,3.27,6.96,2.127,0x8e7a64);
     for(let s of [-1,1])lamp(s*1.41,44.81,3.41,0xffc064)
    }else if(!missing){
     const r=41.28,turn=.758;
     hallLeaf(i,r,turn);
     wall(0,7.96,r,.77,15.932,6.71,0xcbc8bb,'stone',turn);
     near(225,()=>{
      for(let t=0;t<9;t++)box(2.302,.91+t*1.748,r+2.377,.856,1.738,.069,pale,'stone',turn);
      box(-2.26,8.28,r-2.45,.103,15.06,.264,bronze,'metal',turn)
     })
    }else{
     line([-1,1.52,40],[.8,.06,46],1.94,.734,STONE,'stone');debris(0,41,4,12)
    }
    if(i%15>2&&i%15<13){
     wall(0,7.968,31.6,3.36,15.84,.215,0x59453b,25);
     for(let s of [-1,1])box(s*.868,7.88,31.72,.108,15.58,.256,0x997346,'metal');
     if(i%4===0)box(0,7.966,31.3,2.239,15.64,.34,0x73473b,'wood')
    }else{
     box(0,10.95,31.62,3.29,9.89,.23,0x565249,25);
     if(i%15!==0){
      wall(0,2.983,31.65,3.309,5.894,.161,0x59453b,25);
      box(-1.615,3,31.65,.169,6,.242,0x665236,'metal')
     }else{
      permanentGate(0,31.65,0,3.147,2.74,'E0.hall.'+i);
      wall(0,4.383,31.65,3.277,3.243,.25,0x574334,25);
      box(0,2.886,31.81,3.421,.251,.66,bronze,'metal')
     }
     box(0,5.969,31.65,3.36,.16,.467,brassA,'metal')
    }
    if(i%5===0)box(0,15.73,26,.135,.1,25,0xffe29d,'lit')
   })
  }
  for(let p of [7.64,10.32,15.2]){
   ring(0,14.41,0,p,.016,0x85683d,'metal',PI/2,0,0,90);
   ring(0,14.15,0,p,.006,0xffd181,'lit',PI/2,0,0,90)
  }
  for(let a=0;a<12;a++){
   const v=a*TAU/12;rod([15.2*sin(v),14.4,15.2*cos(v)],[15.2*sin(v),16,15.2*cos(v)],.044,brassA)
  }
  finalRecital();
  // Stage and a central aisle. The seated section follows a fan of chords.
  box(0,.295,-14.42,29.67,.582,12.95,0x765137,'wood');
  deck(0,-14.42,29.67,12.95,.57);
  for(let i=0;i<3;i++){
   box(0,.095+i*.085,-7.25-i*.315,8.14,.183+.17*i,.332,0x9b7350,'wood');
   deck(0,-7.25-i*.315,8.14,.39,.186+.18*i)
  }
  box(0,5.37,-20.5,27.177,9.61,.447,0x432423,'cloth');
  for(let j=0;j<56;j++)box((j-27.5)*.48,5.48,-20.21,.294,9.35,.422,j%2?0x571d20:0x712c2b,'cloth',sin(j)*.48);
  for(let s of [-1,1]){
   tornBanner(s*11.4,10.21,-19.75,3.8,9.43,0x773426,'');
   for(let t=0;t<9;t++)crystal((11+rd(-2.2,1.2))*s,.578,rd(-18,-13),rd(1.6,9.41),rd(.16,.82),0xebb464,t,.22)
  }
  near(136,()=>{
   for(let row=0;row<17;row++){
    const r=20+row*1.314,total=floor(1.34*r/.804);
    for(let t=0;t<total;t++){
     let a=mix(-.67,.67,t/(total-1)),x=r*sin(a),z=r*cos(a)-17.37;
     if(abs(x)<1.27||abs(abs(a)-.37)<.032||hypot(x,z)>27||choose(.043))continue;
     const old=choose(.06);
     box(x,.473,z,.67,.145,.681,old?0x493934:0x854338,'cloth',a,old?.74:0);
     box(x+sin(a)*.344,.911,z+cos(a)*.344,.669,.832,.153,0x693433,'cloth',a,.081);
     box(x,.274,z,.101,.448,.103,bronze,'metal');
     block(x,z,.67,.626,0,1.13,a)
    }
   }
  });
  note('scene','尚未念到的名字',0,-10.87,'每当有人走上台阶，讲台上的录音就少掉一秒。只剩下一句开场白，和所有人同时起立的声音。',.576);
  ember('hall','学术会堂 · 末场',3.57,28.97)
 })
}
function observatory(b){
 frame(towerX,towerZ,0,()=>{
  shuttleFins();orbitCage();
  permanentGate(0,10.37,0,3.183,2.723,'ET.front');
  b.gate=xyz(0,.073,11.79);
  for(let s of [-1,1]){
   wall(s*2.411,1.57,10.37,1.62,3.14,.259,0x655644,25);
   wall(s*3.147,1.573,7.188,.291,3.15,6.476,0x655644,25);
   box(s*1.749,1.516,10.61,.213,3.032,.361,bronze,'metal')
  }
  box(0,3.078,7.1,7.22,.571,7.32,0x8f7b61,'metal');
  box(0,2.766,10.583,4.55,.048,.109,0xffc773,'lit');
  cyl(0,.001,1.7,10.27,.158,0x716459,'tile',46);
  for(let k=1;k<=3;k++){
   const y=b.y[k],r=5.89;
   cyl(0,y-.184,5.26,r,.435,0x9d9585,'metal',46);
   ring(0,y-.12,5.26,r,.027,0xd3ab76,'metal');
   for(let j=0;j<42;j++)frame(0,5.26,j*TAU/42,()=>{
    if(j>=18&&j<=24||j===4||j===5||j===6)return;
    box(0,y+.565,r,.052,1.133,.054,0x554537,'metal');
    box(0,y+1.132,r,.889,.084,.103,bronze,'metal');
    box(0,y+.365,r,.885,.654,.072,0x5f6768,'glass');
    block(0,r,.907,.082,y,y+.98,0,'rail')
   })
  }
  note('signal','越过树冠的电波',-1.73,8.67,'从这里看，所有屋顶都是一封封拆过的信。远在天晴之前，树影已经落在了教学中心的窗上。',84)
 });
 onPlan(b,()=>serviceCar(b));b.site=site(b.id,b.name,towerX,towerZ,0,'','spire')
}
function academy(){
 for(let b of buildings)if(b.kind==='spire')observatory(b);else exterior(b);
 academicRing();assemblyHall()
}


// ---- 10-arbor.js ----
// 长明树. Connected woody structure, split trunk and lenticular seed leaves.
// Branch paths have fixed growth angles, individual bends and crown heights.
const canopyGold=[0xba7027,0xf9b444,0xffd363,0xe4902c,0xeab04c,0x93612f];
let rainGold;
function heartWood(){
 frame(TREE.x,TREE.z,0,()=>{
  const char=0x3b2722,sap=0xf8b744,fire=0xffd371;
  groundShadow(0,0,60,60,.95,.07);
  function foliate(q,w,f=.52){
   let p=xyz(...q);
   batch(pineCone(),p,rot(rd(0,TAU),rd(-.45,.45),rd(-.32,.32)),w,w*f,w*rd(.68,1.08),pick(canopyGold),26)
  }
  let path=[[0,-.53,0],[-2,9,0],[.81,19,-1],[1.8,31,-1.42],[-1,43,-.5],[-6,57,5.2],[-2,69,6.14],[4,82,4.36],[8,95,-.87],[1,108,-4.23],[2,125,-9.67],[10,146,-7.84],[12,166,-1.49],[1,183,1.64]];
  braid(path,11.54,0x6e4831,27,.031);
  const stem=new T.CatmullRomCurve3(path.map(p=>V(...p)));
  for(let i=0;i<19;i++){
   let a=i*TAU/19,d=rd(8.4,10.92),h=rd(.478,.941),pts=[],glint=[];
   for(let j=0;j<=26;j++){
    const u=h*j/26,p=stem.getPointAt(u),t=a+u*4.62+sin(10*u+a)*.4;
    const r=d*(1-.81*u)+1.01*sin(t*3.4+u*14);
    pts.push([p.x+r*sin(t),p.y,p.z+r*cos(t)]);
    glint.push([p.x+(r+2.776*(1-u))*sin(t+.135),p.y+.51,p.z+(r+2.73*(1-u))*cos(t+.135)])
   }
   braid(pts,rd(2.64,4.68),i%3===1?0x7e4930:0x4b3528,27,.084);
   if(i%3)braid(glint,rd(.078,.292),sap,28,.044);
   else for(let p=1;p<22;p+=5)braid(glint.slice(p,p+4),.213,fire,'lit',.17,true);
   if(i<14){
    const s=sin(a),c=cos(a),R=rd(21.7,32.5);
    let pts=[[s*4,25.97,c*4],[8*s,11,8*c],[10*s,5.32,10*c],[s*14.3,1.7,c*14.3],[s*17.6,.7,c*17.6],[s*21+c*rd(-4,3),.19,c*21],[R*s,rd(-1.64,.33),R*c]];
    if(c>.71&&abs(s)<.41){pts[3][1]=7.16;pts[4][1]=5.91;pts[5][1]=2.3;pts[5][0]+=5.65}
    snare(pts,rd(2.02,4.33),char,true,8);
    if(i>0&&i<18)block(8.64*s,8.64*c,4.67,5.673,0,23,a);
    for(let j=0;j<4;j++){
     let t=a+rd(-.18,.18),L=R+rd(-7,12);
     snare([[sin(a)*11,1.41,cos(a)*11],[sin(t)*16,.49,cos(t)*16],[sin(t+.12)*20,.072,cos(t+.12)*20],[sin(t)*L,-.34,cos(t)*L]],rd(.16,.812),oldBark,false,2)
    }
   }
  }
  block(0,0,14.8,14.8,0,110);
  // Principal branches rise at different points on the stem. Each splits
  // into four structural forks before it carries a spray of leaf clusters.
  for(let i=0;i<32;i++){
   const a=2.399963*i,t=.239+i*.0209,p=stem.getPointAt(t),height=p.y;
   const base=i<5?rd(76,113):i<14?rd(102,160):i<24?rd(80,131):rd(24,95);
   const spread=base*(.88+.16*cos(a*2)),crownY=rd(32,61)+height*(i>25?.885:1.027);
   let pts=[p.toArray()],origin=atan2(p.x,p.z),twist=rd(-.68,.68);
   for(let j=1;j<=9;j++){
    let u=j/9,b=a+twist*(1-u)+.068*sin(u*20+i),r=spread*u;
    pts.push([p.x+sin(b)*r,mix(height,crownY,pow(u,.78))+3.65*sin(u*9+i),p.z+cos(b)*r])
   }
   let w=rd(2.81,5.22)*(i>24?.63:1);
   braid(pts,w,0x6e4227,27,.021);
   braid(pts.map((q,j)=>[q[0],q[1]-w*max(.06,1-j*.101),q[2]]),w*.072,sap,28,.039,true);
   for(let j=1;j<=5;j++){
    const side=j%2===1?1:-1;
    let q=pts[j+2],g=a+side*rd(.32,1.19),limb=spread*rd(.23,.462);
    let path=[q],up=rd(6,23);
    for(let k=1;k<=5;k++){
     const u=k/5,theta=g+.115*sin(k*i+j);
     path.push([q[0]+limb*u*sin(theta),q[1]+up*u+3.15*sin(u*6)+1.37*(j-3),q[2]+limb*u*cos(theta)])
    }
    braid(path,w*rd(.166,.317),j%2?char:0x9f6432,27,.052);
    if(j%2===0)braid(path.map((p,k)=>[p[0],p[1]-.49*(1.1-k/6),p[2]]),.119,fire,28,.083,true);
    for(let k=2;k<=5;k++){
     const v=path[k],u=rd(5.31,12.86);
     foliate(v,u);foliate([v[0]+rd(-6,6),v[1]+rd(-3,5.4),v[2]+rd(-5,5)],u*.794,.51);
     if(k%2===0){
      let direction=g+(k===2?1:-1)*rd(.72,1.37),r=rd(5.71,15.43),q=[v[0]+sin(direction)*r,v[1]+rd(5,15),v[2]+cos(direction)*r];
      rod(v,q,.39,k===2?0xbd8b42:char,'bark',.05,6);foliate(q,rd(4.36,9.25),.64)
     }
     if(k===5&&i%5<2){
      let l=rd(4.23,24.56);
      let thread=[v,[v[0]-.956,v[1]-.35*l,v[2]+1.56],[v[0]+2.17,v[1]-l*.75,v[2]+1.25],[v[0]+1.29,v[1]-l,v[2]+3.24]];
      braid(thread,.125,0xf29c38,'lit',.088,true);
      for(let z=0;z<7;z++)oval(v[0]+1.29+rd(-.15,.14),v[1]-l-z*.51,v[2]+3.26,.18,.49,.12,z%2?0xffcd6a:0x995c27,'lit',g,.56,.13,0)
     }
    }
   }
  }
  for(let j=0;j<18;j++){
   let a=j*2.389;
   foliate([rd(10,42)*sin(a),rd(150,190),rd(10,42)*cos(a)],rd(12.67,26),.698)
  }
  for(let j=0;j<44;j++){
   let a=j*2.399,r=rd(10.26,26.56);
   let x=sin(a)*r,z=cos(a)*r;
   if(z>0&&abs(x)<4.7)continue;
   if(j%3===1)cluster(x,z,rd(1.27,8.1),0xffbb55);
   if(j%7===0)glow(x,rd(1.21,4.43),z,6.38,0xffb92e,.43);
   scatterField(x,z,rd(2,5),rd(2,6),53,1);
   if(j%4===0)fissure(x,z,a,rd(5.5,18.4),.289,true)
  }
  ember('tree','长明树 · 悬铃',-5.47,19.19);
  poi('talk','recorder','树下的记录者',.73,17.58,'你收集的是此地仅存的四个季节。把它们带回这里，院子就又能过完一年。',.074,{style:1,facing:PI});
  site('tree','长明树',0,0,27.11,'','tree');
  const sparks=[];
  for(let i=0;i<6100;i++){
   let a=i*2.399,r=rd(9.6,148);
   sparks.push(sin(a)*r,rd(1,161),cos(a)*r)
  }
  let g=new T.BufferGeometry();g.setAttribute('position',new T.Float32BufferAttribute(sparks,3));
  let m=new T.ShaderMaterial({uniforms:U,transparent:true,depthWrite:false,blending:T.AdditiveBlending,
   vertexShader:`uniform float uTime;varying float f;void main(){
    float t=uTime*.624,seed=position.x*.326+position.z*.396;
    vec3 p=position;p.y=mod(p.y-t*(.91+.33*sin(seed)),156.)+.043;
    p.x+=1.7*sin(t*.373+seed)+.27*sin(t+p.y);p.z+=2.63*cos(t*.311+seed);
    vec4 v=modelViewMatrix*vec4(p,1.);gl_Position=projectionMatrix*v;
    gl_PointSize=clamp((172.+93.*cos(seed*2.))/(-v.z),1.,13.);f=(.71+.29*cos(t*3.+seed))*smoothstep(0.,4.,p.y);
   }`,
   fragmentShader:`varying float f;void main(){
    vec2 q=gl_PointCoord-.5;float a=1.-smoothstep(.08,.43,length(q*vec2(1.7,.906)));gl_FragColor=vec4(1.,.49,.105,.68*f*a);
   }`});
  rainGold=new T.Points(g,m);rainGold.position.copy(TREE);surface.add(rainGold)
 })
}


// ---- 10-distances.js ----
// Layered foothills. Periodic octaves keep the seam behind the spectator
// invisible and the foothills independent of the traversable terrain tiles.
function westRidges(){
 const prev=random;random=rng(1765);
 const profile=(a,row)=>{
  let t=a+row*2.36,level=0,edge=0;
  for(let j=0;j<7;j++){
   const n=[5,11,26,57,128,226,431][j];
   const u=t*n+sin(t*4)*1.32+cos(t*17)*.053;
   const v=sin(u+.68*cos(t*9+j*1.19))+.42*sin(t*(n+9)+row*2.48);
   level+=v*pow(.617,j);
   edge+=abs(v)*pow(.556,j)
  }
  let w=.85-.34*sin(a+.32);
  return max(13,(56+row*51)*w*(1.041+.3*level+.128*edge))
 };
 for(let row=0;row<4;row++){
  const R=626+row*192,n=row===3?1472:1184,N=19,divide=16;
  for(let seg=0;seg<divide;seg++){
   const v=[],idx=[];
   for(let i=0;i<=n/divide;i++){
    let a=TAU*(seg/divide+i/n);
    for(let j=0;j<=N;j++){
     let u=j/N,wind=sin(a*13+row+.3)*.012;
     let phi=a+.029*sin(u*3.7+a*11.)+wind;
     let r=R+u*322+19*cos(a*4+row*3.16);
     let peak=profile(phi,row),grain=.049*peak*(.5*sin(a*176-u*9)+.25*sin(a*273+u*21));
     let t=u*.943+.035*sin(a*47+row+.31)*sin(PI*u);
     let height=peak*pow(max(0,sin(PI*t)),1.6)+grain*(1-abs(u-.5))-8;
     if(j===N||!j)height=-91;
     let p=i*(N+1)+j;
     v.push(r*sin(a),height,r*cos(a));
     if(i&&j)idx.push(p-N-2,p-1,p,p-N-2,p,p-N-1)
    }
   }
   const o=solid(polygonGeo(v,idx),[0x353d38,0x364445,0x444544,0x515052][row],34);
   o.name='西山远岫'
  }
 }
 // Clustered evergreen silhouettes over the far edge of the road.
 for(let i=0;i<302;i++){
  const a=i*2.39,r=rd(567,673)/max(abs(sin(a)),abs(cos(a)));
  const x=sin(a)*r,z=cos(a)*r;
  for(let j=0;j<9;j++){
   const X=x+rd(-37.1,37.1),Z=z+rd(-37.1,37.1);
   if(abs(X)<556&&abs(Z)<562||waterField(X,Z)<3.3)continue;
   let h=rd(8,26),R=h*rd(.16,.29),c=pick([0x363f35,0x2f3d38,0x373d37,0x484432]);
   const lean=rd(-1.72,1.37);
   rod([X,-.1,Z],[X+lean,h*.87,Z],h*.024,0x423d38,'bark',.29,6);
   for(let v=0;v<4;v++){
    const a=v*2.398+X,m=1-v*.158;
    let x=X+.672*lean+R*.491*m*sin(a),z=Z+R*.526*m*cos(a);
    let y=h*(.51+.104*v+.069*sin(z));
    near(244,()=>rod([X+lean*.4,h*.35,Z],[x,y,z],h*.013,0x483b36,'bark',.24,5));
    crown(x,y,z,R*(.681+.243*m),h*.231,tint(c,1.053+v*.112))
   }
  }
 }
 // Dim, uninhabitable silhouettes beyond the parcel.
 for(let i=0;i<83;i++){
  const a=i*2.41,ra=rd(592,669)/max(abs(sin(a)),abs(cos(a)));
  let x=sin(a)*ra,z=cos(a)*ra;
  if(waterField(x,z)<3||abs(x)<43||sin(a*7)<-.14)continue;
  const h=rd(13,42),count=round(h/3.48),w=rd(15,41);
  frame(x,z,.012,()=>{
   box(0,h*.5-.5,0,w,h,19.62,0x504e4d,34);
   for(let s of [-1,1]){
    for(let j=0;j<count;j++){
     const u=1.744+j*(h-1.44)/count;
     box(0,u,9.841*s,w-1.842,1.87,.17,0x393f42,34);
     if(choose(.27))box(rd(-.3,.3)*w,u,9.99*s,1.86,1.431,.091,0x8e6946,'lit')
    }
    box(s*w*.44,h*.5,0,.681,h+.75,20.169,0x665c56,34)
   }
   box(-w*.17,h+.976,0,w*.33,3.1,8.91,0x3e4545,34)
  })
 }
 random=prev
}
function frontGarden(b){
 if(b.kind==='spire'||b.kind==='college')return;
 const restore=random;random=rng(markSeed(b,457));
 const publicSpace=!['flat','villa','service'].includes(b.kind);
 onPlan(b,()=>{
  const id=sealIndex(b),[iron,cap,trim,flag,gem,tone]=guild[id],w=b.w,d=b.d;
  let W=w*.5,T=b.d/2;
  const span=b.oval?12.41:w-1;
  const free=(x,z,r=1)=>{
   let p=xyz(x,.1,z);
   return !buildingAt(p,r)&&!onRoad(p.x,p.z,r)&&!bridgeAt(p.x,p.z,r)&&waterField(p.x,p.z)>r+.9
  };
  const margin=b.kind==='villa'?1.56:b.kind==='flat'?3.16:3.898;
  apronAt(b,span*.5,margin,T,id);
  if(w<16.56||b.oval){random=restore;return}
  for(let s of [-1,1]){
   for(let j=7.83;j<W-2.21;j+=6.411){
    let x=s*j,Z=T+(publicSpace?5.82:4.11);
    if(!free(x,Z,2.471))continue;
    if(j<11||choose(.39)){
     const l=rd(2.51,4.84);
     box(x,.284,Z,l,.538,.97,0x5f584e);
     box(x,.556,Z,l+.107,.114,1.066,tone);
     box(x,.617,Z,l-.161,.067,.818,0x3a302e,'grass');
     for(let k=-1;k<=1;k++){
      let u=x+l*.302*k;
      bush(u,Z,rd(.65,1.193),pick([0x654934,0x4b5337,0x606345,0x3e4f3d]),.631);
      tuft(u+.324,Z-.034,.639,0x9b7849,false,.546)
     }
     block(x,Z,l,.953,0,.542,0,'rail');
    }else{
     let h=rd(5.6,10.82);
     tree(x,Z,h,pick([0x794e2e,0x554528,0x485936,0x544732]),1);
     near(77,()=>{for(let j=0;j<5;j++)tuft(x+rd(-1.4,1.4),Z+rd(-2,2),rd(.64,1.51),0x776041)})
    }
   }
   let x=s*min(13.29,W*.643);
   if(publicSpace&&free(x,T+7.31,1.17))lamp(x,T+7.31,4.361,id===3?gem:0xffb567)
  }
 });
 random=restore
}


// ---- 10-gate.js ----
// Principal south approach. The pierced rectangle and inscription plinth
// preserve the Yungu silhouette. The surface has lost its lettering.
const arrival=V(gateX+1.17,.063,gateZ+32.27);
function southCourt(){
 frame(gateX,gateZ,0,()=>{
  pad(0,7.8,216,72,0x8a857f,'tile',0,.022);
  const h=12.94,W=48.76,D=9.36;
  for(let s of [-1,1]){
   let x=s*(W*.5-3.16);
   wall(x,5.39,0,6.32,10.78,D,0xbcb8ab);
   for(let j=0;j<7;j++){
    for(let face of [-1,1])box(x,j*1.543,face*(D/2+.026),6.31,.026,.067,0x695d51,'metal');
    box(x-3.161*s,j*1.543,0,.035,.028,D-.014,0x514a3d,'metal')
   }
   for(let j=0;j<3;j++)for(let face of [-1,1])box(x+(j-1)*1.587,5.35,face*(D/2+.006),.033,10.69,.041,0x817b6b,'metal');
   for(let j=0;j<5;j++)box(x-3.16*s,5.35,D/6*(j-2),.032,10.66,.028,0x615342,'metal');
   box(x-s*3.205,1.564,0,.14,2.977,D*.55,0x37383c,25);
   for(let j of [-1,1]){
    box(x-s*3.309,1.478,j*2.68,.194,2.926,.334,bronze,'metal');
    box(x-s*3.409,1.485,j*2.68,.039,2.753,.073,GOLD,'lit')
   }
   box(x,10.346,4.494,6.38,.642,.685,0xa09c93);
   box(x,.417,.019,6.506,.821,9.621,0x6d675d);
   groundShadow(x,0,15.65,21.31,.81,.066);
   lamp(26.42*s,4.82,4.2,0xf68b39);
   snare([[s*10.59,-.19,8.82],[s*14.79,.412,5.44],[s*18,1.02,4.81],[s*18.45,4.4,4.776],[s*21.24,6.27,4.78],[s*20.45,9.37,4.98],[s*23.37,12.25,5.15],[s*25.35,13.6,3.76]],s>0?1.064:.563,coal,true,9);
   for(let j=0;j<6;j++){
    let v=rd(15.46,24);
    snare([[s*21,.124,4.69],[s*(21+rd(-1.7,1.9)),2.34,4.93],[v*s,7.34,4.936],[(v+.38)*s,8.447,4.928],[(v+1.88)*s,13.34,4.89]],rd(.047,.187),darkBark,j%2===0,2);
    crystal(rd(19.1,21.41)*s,.009,rd(4.1,6.2),rd(1.05,4.72),rd(.135,.52),s>0?0xb98042:0x6b97a1,j,.43)
   }
   upheaval(x,5.25,-s*.63,14,1.66);
   fallingGarden(x,h+.12,4.7,6.7,5,0x594238);
   // The two standards are attached to the beam in southFrieze.
   for(let j=0;j<5;j++)bicycle(x+s*rd(4,12),-5.9+j*1.12,rd(.7,1.23));
   for(let j=1;j<11;j++)box((j*2.91+26)*s,.36,-.77,.279,.712,.312,j===3?0x714639:0x756550,'metal',.07)
  }
  southFrieze();
  box(0,11.79,0,W,2.26,D,0xbdb5a8);
  box(0,12.74,0,W+.136,.422,D+.181,0xd6cbba);
  box(0,10.64,0,W,.136,D+.151,0x6d675d,'metal');
  for(let j=0;j<31;j++){
   const x=j*W/31-W/2;
   box(x,11.753,D/2,.028,2.268,.069,0x766e5e,'metal');
   box(x,10.563,0,.038,.061,D,0x383233,'metal')
  }
  for(let j=0;j<6;j++)box(0,10.569,(j/5-.5)*D,36.032,.128,.049,j===0||j===5?0xce885a:0x514738,j%5?'metal':'lit');
  for(let i=0;i<17;i++){
   let a=rd(-12,18);
   if(i%3===0)for(let j=0;j<3;j++)dangling(a+j*.29,10.58,2.37,rd(1.25,4.39));
   oval(a,rd(13.25,13.75),rd(1.61,3.06),rd(.271,1.23),rd(.18,.66),.42,0x42332e,'bark',a,.19,.24,0)
  }
  snare([[24,11.55,4.72],[21,12.46,4.85],[17.2,11.61,5.31],[16.22,10.66,5.16],[13.32,10.475,4.726],[9,11.3,5.11],[6.84,12.44,4.76],[-3.97,12.91,3.77]],.766,oldBark,true,9);
  // Anonymous dark basalt plinth, inlaid astronomical rose.
  let z=12.59;
  oval(0,.031,z,13.51,.064,5.77,0x566141,'grass',0,0,0,3);
  wall(0,.774,z,12.3,1.48,.739,0x433b39);
  box(0,.123,z,12.8,.222,.942,0x837362);
  box(0,1.533,z,12.61,.076,.841,0xb89a65,'metal');
  for(let i=0;i<4;i++)ring(0,.81,z+.388,.486-i*.082,.024,i===1?GOLD:brassA,i===1?'lit':'metal',0);
  near(88,()=>{
   for(let i=0;i<36;i++){
    let a=i*TAU/36,r=i%3?.44:.585;
    line([sin(a)*.367,.81+cos(a)*.367,z+.411],[sin(a)*r,.81+cos(a)*r,z+.412],i%9?.024:.044,.029,brassA)
   }
   for(let s of [-1,1]){
    for(let j=0;j<4;j++){
     const x1=(.69+j*1.35)*s;
     box(x1+s*.582,1.027,z+.389,1.141,.026,.025,bronze,'metal');
     box(x1+s*.582,.58,z+.389,1.141,.026,.025,bronze,'metal');
     box(x1+.61*s,.804,z+.417,.25,.25,.031,brassA,'metal',0,0,.786)
    }
   }
   for(let j=0;j<310;j++){
    let a=j*.71,r=rd(.62,1.01);
    let x=sin(a)*r*11.23,z1=z+cos(a)*4.16*r;
    tuft(x,z1,rd(.22,.57),0x837747,false,.09);
    for(let k=0;k<3;k++)oval(x+rd(-.214,.26),rd(.167,.326),z1+rd(-.2,.2),.116,.102,.109,k===2?0x7e151e:0xa8835c,'leaf',a,.12,.41,0)
   }
  });
  snare([[-8.6,0,14.3],[-7.6,.19,13.67],[-5,1.23,13.1],[-4,1.06,13.12],[-3.212,.143,13.45],[-2.5,.08,14.96]],.39,darkBark,true);
  groundShadow(0,z,17,4.51,.66,.104);
  fissure(1.6,14.84,-.395,21.41,.298,true,.055);
  fissure(-3,24,1.315,17.7,.143,false,.058);
  fissure(2.2,13.01,2.53,14.14,.14,true,.058);
  fissure(7.14,4.78,1.57,15.39,.17,false,.058);
  scatterField(-2,26,9.2,9.9,348,1);scatterField(2.7,13.12,14.61,6.28,274);scatterField(7,4.5,11.12,8.46,282,3);
  cluster(-8.38,16.85,2.32,0xffab53);
  ember('south','一号门 · 迟来的新生',6.14,17.68);
  note('letter','褪色的录取信',2.83,15.54,'报到日期被雨水洇开，只剩下一个秋字。信封上的蜡印像一圈涟漪。\n\n背面有四种笔迹，写着同一件事。请到书院来。');
  site('south','一号门',0,0,10.84,'','gate')
 });
 // The water feature in front of the gate is a real depression.
 for(let s of [-1,1]){
  let x=gateX+s*23.78;
  street(x,gateZ-12,x,SZ(1070),16.67);
  street(x,SZ(1070),SX(s<0?623:764),SZ(1070),10.7);
  for(let j=0;j<16;j++){
   let z=gateZ-16.34-j*7.118;
   if(j%2===0)lamp(x+9.5*s,z,6.71);
   let X=x+15.69*s;
   if(j===6||j===7)continue;
   tree(X,z,rd(8.14,13.65),pick([0x725b37,0x63452b,0x9d6539,0x535e3c]),1);
   tuft(X,z,rd(.92,2.772));
   if(j%4===2)bench(x+10.72*s,z,-s*PI/2)
  }
  for(let j=0;j<6;j++)lamp(gateX+s*8.85,SZ(1142+j*9.33),2.27,0xfbb657)
 }
 street(SX(500),SZ(1143),SX(912),SZ(1143),11,0x6b685f,'asphalt');
 street(SX(541),SZ(1072),SX(852),SZ(1072),10.4);
 street(gateX,SZ(1133),gateX,SZ(1075),23.74);
 ring(gateX,.044,SZ(1104),16.48,.029,0x9d7950,'metal');
 for(let j=0;j<30;j++){
  let a=j*TAU/30;
  frame(gateX,SZ(1104),a,()=>{
   box(0,.052,13.1,.117,.018,j%5===0?6.27:3.24,brassA,'metal');
   if(j%5===0)crystal(0,.09,17.36,rd(.55,2.78),.157,0xe3a758,a,.3)
  })
 }
 for(let s of [-1,1]){
  street(SX(s<0?623:764),SZ(967),gateX+s*6.8,SZ(967),11.1);
  street(gateX+s*6.8,SZ(967),gateX+s*6.8,102,8.72)
 }
}



// ---- 10-houses.js ----
// Shared courts retain the L-shaped returns of the plan. Different damage,
// furnishings and leaf material give each residence a separate history.
function houses(){
 for(let i=0;i<4;i++){
  let b=estate.get('H'+(i+1)),data=collegeData[i];
  const [x,z,letter,phrase,name,c,leaf,glint,token,flavour]=data;
  onPlan(b,()=>{
   let center=32.7;
   pad(0,center,49.82,39.14,0x877f74,'tile');
   for(let j=0;j<2;j++){
    let r=7.71+j*.48;
    ring(0,.068,center,r,.011,c,'metal',PI/2,0,0,68)
   }
   for(let j of [-1,1]){
    for(let a=0;a<3;a++){
     let z=17.44+a*11.14;
     let X=j*19.716;
     bench(X,z,-j*PI/2);
     lamp(X+j*2.63,z-3.61,3.346,glint);
     tree(X+j*3,z+2.32,rd(6.08,10.7),tint(leaf,rd(.61,.86)),1);
     tuft(X+j,z+1.77,rd(.96,1.75),0x766645)
    }
    for(let t=0;t<4;t++)bicycle(j*(7.17+t*1.21),12.61,rd(-1.11,.59));
    tornBanner(6.66*j,9.78,b.d/2+1.48,2.197,6.16,c,'');
    for(let k=0;k<7;k++)box(6.657*j+(k-3)*.323,9.936,b.d/2+1.21,.058,.445,.823,bronze,'metal');
    box(j*6.66,9.81,b.d/2+1.471,2.44,.12,.153,brassA,'metal')
   }
   for(let j=0;j<8;j++){
    let a=TAU*(j+.5)/8;
    let u=6.21*sin(a),v=center+6.21*cos(a);
    if(j%2)glow(u,.54,v,3.49,glint,.49);
    cyl(u,.419,v,.236,.831,c,'stone',8,.72);ring(u,.811,v,.217,.077,brassA,'metal');
    crystal(u,.817,v,.491,.129,glint,a,.07)
   }
   for(let j=0;j<13;j++)scatterField(rd(-14,14),rd(15,48),4,6,47,i+1);
   frame(0,center,0,()=>{
    cyl(0,.057,0,4.51,.12,0x524638,'grass',41);groundShadow(0,0,14.22,13,.57,.143);
    tree(0,0,14.6,leaf);
    if(i===0){
     for(let j=0;j<31;j++){
      let a=j*2.39;metalLeaf(sin(a)*3.04,.13,cos(a)*3.04,rd(.22,.39),rd(1,4),0xbd8543,rd(.43,.98),a);
      if(j%4===1)husk(5.77*sin(a),5.77*cos(a),.53)
     }
     for(let j=0;j<5;j++)ring(0,1.18+j*2.4,0,1.98-j*.127,.026,j%2?glint:brassA,j%2?'lit':'metal',1.234,.55*j)
    }else if(i===1){
     for(let j=0;j<11;j++){
      let a=j*2.399;
      let s=sin(a),t=cos(a);
      snare([[.42*s,6.36,.61*t],[1.39*s,3.3,1.33*t],[2.37*s,2.83,2.23*t],[3.63*s,.318,3.55*t],[4.74*s,0,4.63*t]],.437,0x47382e,j%2,4);
      bush(3*s,3*t,1.52,leaf);
      metalLeaf(3*s,.14,3*t,.64,rd(2.4,5.5),0x408564,.3,a)
     }
     for(let j of [-1,1])frame(12*j,-9.03,.21*j,()=>{
      for(let s of [-1,1])for(let t of [-1,1]){
       cyl(s*2.4,1.81,t*3.52,.092,3.62,0x745436);
       line([s*2.4,3.62,t*3.52],[0,5.231,t*3.52],.124,.111,0x845d42)
      }
      box(0,5.236,0,.15,.193,7.22,bronze,'metal');
      for(let y of [-3.51,0,3.51])brokenPane(0,.14,y,4.6,3.512,true);
      for(let k=0;k<18;k++)bush(rd(-1,1),rd(-3.44,3.44),rd(.5,1.66),0x507450)
     })
    }else if(i===2){
     for(let u of [-1,1]){
      frame(12*u,-2,-PI/2*u,()=>{
       for(let s of [-1,1]){
        wall(3.51*s,3.13,0,.343,6.268,.351,0x563932,'wood');
        tornBanner(2.4*s,5.8,.24,1.938,4.87,0x862619,'')
       }
       arch(0,6.26,0,3.515,0x815440,.321,18);
       for(let j=0;j<4;j++){
        let h=rd(1.58,4.097),x=rd(-1.5,1.5);
        line([x,9.474,0],[x,h,0],.02,.02,brassA);
        oval(x,h,0,.436,.588,.424,0xbd412a,'cloth',0,0,.32,1);
        for(let s of [-1,1])ring(x,h+s*.386,0,.325,.033,0xff862c,'lit');
        glow(x,h,0,2.61,0xfb5e1a,.42)
       }
      })
     }
     for(let j=0;j<19;j++)metalLeaf(.94,.57,.86,.271,rd(2.3,5.1),j%2?0xab4446:0xbb7a26,rd(.86,1.63),j*2.39)
    }else{
     for(let j=0;j<41;j++){
      let a=j*2.399,b=rd(1.06,4.67),h=rd(1.348,6.45);
      crystal(sin(a)*b,.112,cos(a)*b,h,rd(.09,.361),0x9bccee,a,rd(.162,.626));
      if(j%3===1){
       let u=sin(a)*b,z=cos(a)*b,y=rd(4,10);
       rod([0,12,0],[u,y,z],.014,0xa7b4bd);
       crystal(u,y-1.93,z,1.93,.098,0xafc8f4,a,.07)
      }
     }
     for(let j=0;j<15;j++)box(rd(-10,10),.08,rd(-12,13),rd(.47,2.83),.018,rd(.31,1.174),0x7598a7,'glass',rd(0,PI))
    }
   });
   note('tree'+(i+1),name+' · '+token,0,center-5.54,flavour,0,{category:'树签'});
   ember(b.id+'-fire',name+' · 庭院',-6.21,18.52);
   for(let k=0;k<b.n;k++){
    const s=k%2?-1:1;
    let u=k===0?'迎新卡':k===6?'屋檐下的照片':storyFloors[i][k-1];
    let desc=k===0?'“'+phrase+'”。纸卡的背面有一幅小小的地图。院子里用金墨画了一棵树。':k===6?'照片里的人坐在最高一层，腿从阳台边缘垂下。天空中挂着两个不同季节的月亮。':roomTales[i][k-1];
    note('dorm'+i+'_'+k,name+' · '+u,s*(8.19+k*2.422),.258,desc,b.y[k],{category:'寝室'})
   }
   note('roof'+i,'屋顶见 · '+letter,5.72,.82,'高处只听得到风响。有人把洗好的衣服晾在了风里。',b.H);
   fissure(-14,17.81,1.16,15.31,.124,i===0)
  })
 }
 frame(ENTRY.x,ENTRY.z,0,()=>{
  pad(-11,0,51,19.51,0x817466,'tile',0,.039);
  for(let j of [-1,1]){
   wall(.6,3.45,j*8.92,4.31,6.897,2.417,0xa7886a);
   box(.54,7.17,j*8.9,5.06,.656,3.12,0x6f6353);
   lamp(-7,j*7.71,3.53);tornBanner(.59,6.92,j*8.13,2.26,4.27,0x682b2a,'')
  }
  box(0,7.429,0,5.351,.772,21.21,0x896d54);
  for(let x of [-26,-18]){
   box(x,2.804,4.53,6.33,.214,3.22,0x862a22,'cloth');
   for(let s of [-1,1])for(let v of [-1,1])box(x+2.97*s,1.414,4.53+v*1.38,.089,2.82,.077,bronze,'metal');
   wall(x,.793,4.233,4.817,.172,.813,0x785235,'wood');
   for(let v of [-1,1])box(x+2.16*v,.38,4.31,.19,.751,.599,oil,'metal');
   for(let j=0;j<9;j++)box(x+rd(-2.2,2.2),.891+.007*j,4.263,.253,.014,.346,0xa69979,'cloth',rd(-.6,.6))
  }
  poi('talk','welcome','迎新同学',-18.58,5.23,'',.066,{style:0,facing:0});
  note('badge','没有名字的胸卡',-25.1,3.64,'背面有四个小孔，正好能挂上四枚树签。');
  site('east','书院东门',-2.22,0,8.64,'','gate')
 });
 const b=estate.get('H5');
 onPlan(b,()=>{
  poi('talk','merchant','掌勺的人',3.09,b.d/2-3.23,'还有最后一份热饭。等它凉之前，先替我尝一口。',.067,{style:2,facing:PI});
  note('meal','循环的小票',-3.69,b.d/2-4.09,'从三楼到负一楼，最后一笔消费始终发生在同一秒。')
 });
 for(let [id,k,msg] of [['F17','泡软的饭票','碗底的字，只在热气散尽的时候才看得清。'],['C19','地下一层','在这下面，天色只由柜台上的一盏台灯决定。'],['C18','午餐铃','其中一张桌上放着十七双筷子。'],['C17','铁盘','把汤匙翻过来，有一棵树长在你的倒影里。']]){
  let e=estate.get(id);
  if(id==='C19')inLayer(under,()=>onPlan(e,()=>note('meal-'+id,k,0,4,msg,-6)));
  else onPlan(e,()=>note('meal-'+id,k,0,4,msg,e.y[1]))
 }
}


// ---- 10-landscape.js ----
// Public paths traced from the master plan. Paths yield to the water and to
// the building foundations. Rendered path segments are also the map geometry.
function pavement(nodes,width=5,drive=false){
 const c=drive?0x57534e:0x928779;
 for(let k=1;k<nodes.length;k++){
  let p=nodes[k-1],q=nodes[k],len=hypot(p[0]-q[0],p[1]-q[1]);
  const n=ceilN(len/2.31),sample=t=>[mix(p[0],q[0],t/n),mix(p[1],q[1],t/n)];
  let start=null;
  for(let j=0;j<=n;j++){
   let [x,z]=sample(j);
   const ok=waterField(x,z)>1.39&&!buildingAt({x,z,y:0},-.31);
   if(start===null&&ok)start=j;
   else if(start!==null&&(!ok||j===n)){
    let [x0,z0]=sample(start),[x1,z1]=sample(ok?n:j-1);
    if(j>start+1){
     street(x0,z0,x1,z1,width,c,drive?'asphalt':'tile',drive?.009:.024);
     if(drive){
      let a=atan2(x1-x0,z1-z0),l=hypot(x1-x0,z1-z0);
      frame((x0+x1)/2,(z0+z1)/2,a,()=>{
       for(let s of [-1,1])box(s*width*.436,.023,0,.095,.011,l,0xb3a589,'raw');
       for(let t=-l/2+2;t<l/2;t+=6.1)box(0,.026,t,.091,.009,2.08,0xd1aa69,'raw');
       for(let t=-l/2+5.971;t<l/2;t+=24.35){
        let X=pick([-1,1])*(width*.5+.794),p=xyz(X,0,t);
        if(!buildingAt(p,2)&&waterField(p.x,p.z)>1.1)lamp(X,t,6.16,0xd7a966)
       }
      })
     }
    }
    start=null
   }
  }
 }
}
function streets(){
 const a1=estate.get('A1'),step=globalAt(a1,0,a1.d/2+10.763);
 pavement([[step.x,step.z],[SX(639),step.z],[SX(667),SZ(1106)],[gateX,SZ(1106)]],8.37);
 function r(width,road,...coords){pavement(coords.map(a=>plan(...a)),width,road)}
 r(8.2,true,[168,1254],[139,1070],[139,152],[167,112],[504,109],[822,130],[1046,165],[1261,215],[1281,274],[1281,1112],[1272,1219],[991,1246],[539,1246],[168,1254]);
 for(let trace of [
  [[139,622],[311,622],[430,622],[571,622],[616,589],[693,516],[778,535]],
  [[143,516],[415,516],[565,516],[643,516],[716,516],[858,512],[902,533]],
  [[145,409],[377,409],[464,409],[540,409],[693,409],[882,409]],
  [[141,264],[416,264],[416,318],[411,411],[411,514],[394,539],[361,625],[338,727],[359,822],[396,879],[408,939],[409,1046],[489,1069],[533,1070],[541,1246]],
  [[140,1049],[264,1049],[385,1049],[466,1053],[564,1070]],
  [[147,1145],[356,1145],[420,1144],[536,1144]],
  [[138,822],[333,822],[464,822],[588,822]],
  [[139,946],[316,946],[411,946],[455,949]],
  [[693,109],[693,273],[693,413],[693,522]],
  [[693,216],[850,216],[851,302],[896,305],[1017,306],[1031,317],[1118,317],[1118,409],[1277,409]],
  [[896,310],[896,471],[895,532],[995,532],[998,663],[1081,666],[1115,683],[1268,682]],
  [[750,474],[1118,474],[1118,686],[1118,802],[1278,802]],
  [[1116,681],[1099,731],[1099,838],[1122,1012],[1269,1005]],
  [[544,751],[458,751],[456,893],[489,904],[603,904],[621,962],[759,962],[793,906],[946,907],[974,884],[997,826],[998,665],[804,665]],
  [[763,1068],[811,966],[973,975],[1061,1052],[1134,1081],[1278,1081]],
  [[471,1145],[523,1145],[535,1199],[545,1245]],
  [[179,1069],[248,1072],[265,1068],[269,1092],[273,1181],[305,1246]],
  [[170,189],[403,189],[417,208],[418,289]]
 ])r(6.91,true,...trace);
 for(let z of [306,345,386,427,468,531,554,592,647,700,762,796,869,902,995,1026,1092,1182])r(3.72,false,[139,z],[394,z]);
 for(let x of [165,246,341])r(3.47,false,[x,253],[x,1248]);
 for(let trace of [
  [[1084,326],[1084,272],[991,265],[941,260],[895,220]],
  [[1060,175],[1060,310],[1166,323],[1166,400],[1165,501],[1168,570],[1241,619]],
  [[1121,260],[1257,258],[1271,577]],[[1212,296],[1212,537]],[[1123,520],[1262,518]],
  [[814,119],[811,266],[694,281],[576,222],[564,132]],[[416,344],[521,344],[650,369],[694,410]],
  [[753,439],[752,511],[833,513],[840,583],[903,585],[950,663]],
  [[434,619],[436,750],[413,790],[416,821]],[[518,408],[531,501],[535,662]],
  [[988,757],[954,757],[934,843],[906,867],[830,912]],
  [[410,1047],[457,1001],[520,1013],[563,1021],[617,1039]],
  [[892,974],[887,1011],[978,1044],[1023,1159],[1055,1206],[1277,1206]],
  [[1047,1031],[1047,1143],[1047,1237]]
 ])r(4.11,false,...trace);
 for(let b of buildings){
  let q=globalAt(b,0,b.d/2+.08),p=globalAt(b,0,b.d/2+(b.kind==='flat'?12.4:8.23));
  if(b.kind!=='spire')pavement([[q.x,q.z],[p.x,p.z]],b.kind==='villa'?2.21:4.58);
  if(b.kind==='flat'){
   onPlan(b,()=>{
    for(let j of [-1,1]){
     for(let i=0;i<3;i++)bicycle(j*(6.23+i*1.716),b.d/2+3.287,rd(-1.6,1.6));
     bench(j*(b.w*.5-3.43),b.d/2+3.61);
     groundShadow(0,b.d/2+.31,b.w*1.25,8.28,.6,.06)
    }
   })
  }
 }
}
function academicGreen(){
 for(let r of [106.14,117.42]){
  let p=[];
  for(let i=0;i<=85;i++)p.push([sin(i*TAU/85)*r,cos(i*TAU/85)*r]);
  pavement(p,r<110?3.41:4.16)
 }
 for(let line of [
  [[906,152],[895,264],[906,386],[874,421],[829,434],[568,454]],
  [[1118,212],[984,305],[916,389],[884,428],[883,574],[909,754],[901,861]],
  [[665,239],[720,295],[874,414],[775,300],[733,224]],
  [[877,405],[862,302],[812,193]],
  [[882,431],[733,545],[588,586]],[[601,655],[758,585],[882,431]],
  [[872,444],[831,583],[769,729],[718,791]],[[879,524],[935,475],[940,429],[945,357],[1020,293],[1163,296]],
  [[815,807],[855,679],[888,622],[987,558],[1008,523]],
  [[952,852],[965,716],[1048,572],[1072,544],[1044,720],[1012,829]],
  [[1136,759],[1117,679],[1102,626],[1104,545],[1177,689]],[[1178,474],[1236,627],[1241,643]],
  [[1131,551],[1188,590],[1220,627]],[[1191,439],[1322,439]],
  [[660,296],[839,407]],[[688,804],[746,714],[836,632]]
 ])pavement(line.map(a=>[MX(a[0]),MZ(a[1])]),4.33);
 const p=[[-7.63,-31.7],[-6.49,-78.77],[gateX,-154],[gateX,-241]];
 pavement(p,7.12);
 for(let j=0;j<48;j++){
  let a=j*TAU/48,p=V(111*sin(a),0,111*cos(a));
  if(dist(p,xz(hallX,hallZ))>44){
   if(j%3===1)bench(p.x,p.z,a+PI);
   if(j%2===0)lamp(p.x,p.z,4.71);
   if(j%4===1)tree(p.x+1.12,p.z+2.37,rd(5,9),0x99643d)
  }
 }
 for(let r=0;r<441;r++){
  let a=r*2.4,d=rd(13,111),p=xz(sin(a)*d,cos(a)*d);
  if(onRoad(p.x,p.z,.55)||dist(p,xz(hallX,hallZ))<46.96)continue;
  tuft(p.x,p.z,rd(.5,2.54),pick([0x846239,0x63552e,0x445039]));
  if(r%15===0)bush(p.x,p.z,1.498)
 }
}
function sportsGround(){
 const cx=SX(1197),cz=SZ(907);
 frame(cx,cz,0,()=>{
  runningTrack();
  for(let s of [-1,1]){
   box(s*32.35,.06,0,.11,.017,102.38,IVORY,'raw');box(0,.06,s*51.15,64.7,.018,.113,IVORY,'raw');
   for(let t of [-1,1]){
    box(t*3.67,1.222,s*51.17,.11,2.448,.116,pale,'metal');
    box(t*18.184,.06,s*42.9,.116,.014,16.5,IVORY,'raw')
   }
   box(0,.06,s*34.66,36.369,.018,.114,IVORY,'raw');
   box(0,2.444,s*51.17,7.438,.11,.117,IVORY,'metal');
   for(let t of [-1,1]){
    cyl(t*51.62,10.65,53*s,.35,21.3,0x645e52,'metal',12,.72);
    box(t*51.62,21.51,53*s,4.36,2.36,.22,oil,'metal',0,.26);
    for(let j=0;j<4;j++)for(let k=0;k<2;k++)box(t*51.62+j-1.5,21.04+k,53*s-s*.23,.774,.748,.142,0xdacc99,'lit')
   }
  }
  box(0,.06,0,64.71,.018,.125,pale,'raw');
  ring(0,.075,0,9.15,.007,pale,'raw',PI/2,0,0,64);
  for(let j=0;j<21;j++){
   if(j%7===0)continue;
   let n=rd(-16,19),m=rd(-42,42);
   tuft(n,m,rd(.87,1.39));if(j%3===0)scatterField(n,m,3.05,2.38,36,1)
  }
  fissure(-31.11,10.18,1.42,45.11,.245,true,.078);
  note('sport','七十六秒',1.68,2.62,'秒表停在七十六秒。另一条跑道上的脚印已经绕过终点线许多次。');
  site('track','田径场',0,0,51,'','sport');
  mapShape('track',0,0,96.5,179.8)
 });
 for(let i=0;i<4;i++)for(let j=0;j<3;j++){
  let x=SX(1046+i*20),z=SZ(904+j*36);
  pad(x,z,17.35,29.86,0x456259,'asphalt',0,.051);
  for(let s of [-1,1]){
   box(x+s*7.477,.067,z,.064,.013,27.47,IVORY,'raw');box(x,.067,z+s*13.72,14.96,.013,.071,IVORY,'raw');
   box(x,1.663,z+s*13.29,.13,3.34,.129,0x592b22,'metal');
   box(x,3.405,z+s*12.74,1.856,1.066,.092,0x887b66);
   ring(x,3.054,z+s*12.321,.221,.081,0xd3753a,'metal',PI/2,0,0,18)
  }
  ring(x,.077,z,1.785,.02,IVORY,'raw')
 }
}
function avenues(){
 for(let i=0;i<3141;i++){
  let x=rd(-494,524),z=rd(-503,508),p=V(x,0,z),d=hypot(x,z);
  if(d<121||isRing(x,z,3)||buildingAt(p,5.88)||onRoad(x,z,2.01)||waterField(x,z)<3.77||bridgeAt(x,z,2.8))continue;
  if(dist(p,TREE)<34||abs(x-SX(1197))<58&&abs(z-SZ(907))<87||abs(x-gateX)<84&&z>336)continue;
  if(choose(.5))tree(x,z,rd(5.65,15.61),pick(foliageColors),choose(.23)?1:0);
  else if(choose(.5))bush(x,z,rd(.93,2.14));
  tuft(x-.18,z+.86,rd(.73,2.51),0x685934)
 }
 for(let j=0;j<2404;j++){
  let x=rd(-483,519),z=rd(-505,501),p=V(x,0,z);
  if(buildingAt(p,1)||waterField(x,z)<1.7||isRing(x,z,2.4)||onRoad(x,z,0)||bridgeAt(x,z,1.2))continue;
  tuft(x,z,rd(1,2.6),0x5f593b);
  if(j%22===1)debris(x,z,5.67,10)
 }
}
function landscape(){
 westRidges();streets();southCourt();academicGreen();sportsGround();avenues();riverPlanting();
 perimeter();
 for(const b of buildings)frontGarden(b);
 site('north','北门',...plan(693,122),11.78,'','gate');
 frame(...plan(693,122),0,()=>{
  for(let s of [-1,1]){
   wall(s*18.22,3.47,0,7.26,6.97,11.75,0xb29f84);
   box(s*18.22,2.47,5.92,6.2,3.37,.131,0x536065,25);
   box(s*18.22,4.14,6.64,6.54,.26,1.67,bronze,'metal');
   fallingGarden(s*18.22,6.9,5.9,7.1,3.44,0x6a6242)
  }
  box(0,7.44,0,45.35,1.22,12.33,0xc9bda1);
  ember('north','北门 · 风雪',6.6,6.9)
 });
 for(let id of ['F17','C17','C19','E12','H5','J1']){
  let b=estate.get(id);
  onPlan(b,()=>ember(id+'-fire',b.name+' · 门前',-3.28,b.d/2+5.12))
 }
}


// ---- 10-perimeter.js ----
// Parcel outline in master-plan coordinates. Secondary gate labels describe
// the game routes. They are not campus access instructions or gate numbers.
const boundaryLines=[],campusGates=[];
function perimeter(){
 const before=random;random=rng(90613);
 const nodes=[
  [126,146],[150,92],[444,97],[585,106],[693,119,43,'north','北门'],
  [830,121],[1012,145],[1126,174],[1268,210],[1291,252],
  [1291,406,16,'eastCourt','书院东外门'],[1291,624],
  [1291,681,14,'eastField','体育馆东门'],[1291,1008],
  [1291,1081,12,'eastGarden','东南庭院门'],[1291,1213],[1273,1236],[977,1255],
  [789,1261],[743,1214],[693,1214,48.74,'south','一号门'],[643,1214],[612,1261],
  [541,1261,18,'southLife','生活区南门'],[343,1267],[169,1269],[126,1249],
  [126,1049,15,'westHome','生活区西门'],[126,808],[126,622,17,'westStudy','学术西门'],
  [126,409,14,'westGardens','西北生活区门'],[126,148]
 ];
 for(let i=0;i<nodes.length;i++){
  const [u,v,w,id,name]=nodes[i];
  if(!w)continue;
  let x=SX(u),z=SZ(v),a=u===126?-PI*.5:u===1291?PI*.5:0;
  campusGates.push({x,z,w,id,name,a});
  if(id==='north'||id==='south')continue;
  site(id,name,x,z,w*.62,'','gate');
  frame(x,z,a,()=>sideGate(w,id))
 }
 for(let i=1;i<nodes.length;i++){
  const [a,b,r]=nodes[i-1],[c,d,s]=nodes[i];
  const start=V(SX(a),0,SZ(b)),end=V(SX(c),0,SZ(d)),dir=end.clone().sub(start).normalize();
  if(r)start.addScaledVector(dir,r/2-.25);
  if(s)end.addScaledVector(dir,-s/2+.25);
  let len=dist(start,end),n=ceilN(len/7.15);
  if(len<=0)continue;
  const w=len/n,yaw=atan2(-dir.z,dir.x);
  for(let j=0;j<n;j++){
   const p=start.clone().lerp(end,(j+.5)/n),wet=waterField(p.x,p.z)<-.1;
   boundaryLines.push([start.clone().lerp(end,j/n),start.clone().lerp(end,(j+1)/n)]);
   frame(p.x,p.z,yaw,()=>{
    const y=wet?1.74:.054;
    wall(0,y+.384,0,w+.015,.788,.58,0x5b5652);
    box(0,y+.837,0,w+.032,.123,.735,0x8c765a);
    for(let h of [1.087,2.02])box(0,y+h,0,w,.082,.107,0x493a32,'metal');
    wall(-w*.5,y+1.199,0,.589,2.493,.624,0x756655);
    block(0,0,w,.138,y+.711,y+2.16,0,'rail');
    near(148,()=>{
     const count=ceilN(w/.29);
     for(let m=1;m<count;m++){
      let x=w*(m/count-.5),h=1.39+.073*sin(m*.77);
      box(x,y+.838+h*.5,0,.049,h,.061,0x493d36,'metal');
      if(m%2===1)cyl(x,y+.912+h,0,.077,.21,0x83684d,'metal',4,.024)
     }
     box(-w*.5,y+2.447,0,.692,.17,.739,bronze,'metal');
     box(-w*.5,y+2.59,0,.517,.137,.572,0x524233,'stone')
    });
    if((j+2*i)%5===0){
     cyl(-w*.5,y+2.701,0,.18,.429,0xd99656,'lit',6,.927);
     cyl(-w*.5,y+3.034,0,.297,.319,0x5e4936,'metal',6,.08);
     glow(-w*.5,y+2.832,0,2.91,0xffaf5b,.43)
    }else if(!wet&&j%3===1){
     bush(-w*.38,-.981,1.09,0x534f37)
    }
   })
  }
 }
 random=before
}
function sideGate(w,id){
 const h=w*.338+1.51;
 for(let s of [-1,1]){
  const x=s*(w/2-1.08);
  wall(x,h/2,0,2.27,h,3.13,0x65584b);
  for(let v of [-1,1]){
   for(let t of [-1,1]){
    box(x+.806*t,h*.526,v*1.574,.14,h*1.05,.21,0x96714a,'metal');
    box(x+.782*t,h*.517,v*1.692,.05,h*.88,.075,0xd19253,'lit')
   }
   box(x,h*.5,v*1.563,1.257,h*.88,.212,0x393735,'metal');
   ring(x,h*.64,v*1.881,.597,.068,0xd39b57,'metal',0);
   for(let i=0;i<3;i++)box(x,h*.64,v*1.9,.074,1.691,.091,brassA,'metal',0,0,i*PI/3);
   lamp(x-s*1.73,v*2.59,3.372,0xffaf63)
  }
  for(let k=0;k<4;k++){
   box(x,.21+k*.19,0,2.73-k*.125,.187,3.791-.114*k,0x69594b);
   box(x,h-.29+k*.228,0,2.467+k*.222,.186,3.613+k*.174,k===1?brassA:0x6a5643,'metal')
  }
  for(let j=-1;j<2;j++)cyl(x+j*.774,h+.71,0,.469,j?1.519:2.849,bronze,'metal',7,.029);
  for(let q=0;q<2;q++){
   const at=t=>[x*(1-pow(t,1.77)),h*.389+t*h*.617+.39*sin(t*PI)+.247*q,.491-.992*q];
   for(let j=0;j<12;j++)line(at(j/12),at((j+1)/12),.27,.31,0x806345,'metal')
  }
 }
 box(0,h+.12,0,w+.99,.874,2.09,0x514336);
 box(0,h+.624,0,w+1.316,.273,2.246,bronze,'metal');
 for(let z of [-1.139,1.139]){
  ring(0,h+.142,z,1.027,.064,brassA,'metal',0);
  ring(0,h+.142,z,.619,.017,0xfabc72,'lit',0);
  box(0,h+.142,z,.669,.668,.238,brassA,'metal',0,0,.785)
 }
 pad(0,0,w+.34,22.719,0x7f725c,'tile',0,.046);
 if(id!=='southLife')fissure(.8,3.81,.574,7.39,.086,false,.086)
}
function runningTrack(){
 // A single closed track surface around a separate turf disc. The end
 // circles must never share the rectangle's depth, even at a low angle.
 const n=92,d=41.64;
 function contour(i,r){
  let end=i<=n?1:-1,a=(i%(n+1))*PI/n+(end<0?PI:0);
  return [cos(a)*r,d*end+sin(a)*r]
 }
 function stadium(r0,r1,c,y,m){
  const v=[],ix=[],total=(n+1)*2;
  for(let i=0;i<total;i++){
   for(let r of [r0,r1]){
    const [x,z]=r===0?[0,0]:contour(i,r);
    v.push(...xyz(x,y,z).toArray())
   }
   const j=2*i,k=2*((i+1)%total);
   ix.push(j,k,j+1,j+1,k,k+1)
  }
  const o=solid(polygonGeo(v,ix),c,m);o.name='田径场'
 }
 stadium(0,36.5,0x476044,.054,'grass');
 stadium(36.5,46.26,0x754436,.054,'asphalt');
 for(let j=0;j<=8;j++)stadium(36.5+j*1.22-.027,36.5+j*1.22+.027,0xbfa88b,.071,'raw')
}


// ---- 10-thresholds.js ----
// Pad the walkway up to the stone threshold. The path is meant to meet
// the step, so testing onRoad() here would drop precisely the needed pads.
function apronAt(b,half,margin,edge,style){
 let depth=margin;
 const good=(x,z)=>{
  const p=xyz(x,.076,z);
  return waterField(p.x,p.z)>.686&&!bridgeAt(p.x,p.z,.23)&&!buildingAt(p,.02)
 };
 while(depth>1.24&&!good(0,edge+depth))depth-=.42;
 if(depth<=1.24)return;
 let l=0,r=0;
 for(let i=1;i<=ceilN(half);i++){
  let x=min(i,half);
  if(l>=i-1&&good(-x,edge+depth)&&good(-x,edge+depth*.49))l=x;
  if(r>=i-1&&good(x,edge+depth)&&good(x,edge+depth*.49))r=x
 }
 if(l+r<3.)return;
 const center=(r-l)*.5,span=l+r;
 const [iron,cap,trim,flag,gem,tone]=guild[style];
 pad(center,edge+depth*.5,span,depth,0x807666,'tile',0,.031);
 pad(center,edge+depth-.103,span,.213,0x4e4641,'stone',0,.033);
 if(l>=2.44&&r>=2.44)for(const s of [-1,1]){
  pad(s*2.23,edge+depth*.5,.127,depth,cap,1,0,.034);
  if(b.kind==='villa')continue;
  near(78,()=>{
   for(let i=0;i<3;i++)box(s*1.944,.044,edge+.719+i*.563,.368,.015,.037,trim,29,.78*s);
   if(style%2===1)quill(2.39*s,.017,edge+depth-.187,.261,.376,.034,trim,0,-PI/2,s*.127,2)
  })
 }
 if(b.kind!=='flat')return;
 const left=min(half,span/2);
 near(113,()=>{
  for(let s of [-1,1]){
   for(let i=0;i<3;i++){
    const x=s*(3.261+i*.473),z=edge+depth-.328;
    if(x<1-l||x>r-1)continue;
    box(x,.052,z,.267,.029,.344,iron,29);
    for(let j=0;j<5;j++)box(x+.048*(j-2),.072,z,.019,.019,.297,cap,29)
   }
   const X=s*min(.712*left,6.46),Z=edge+depth+.833,p=xyz(X,0,Z);
   if(!good(X,Z)||onRoad(p.x,p.z,.31)||abs(X)<3.7)continue;
   lamp(X,Z,3.023,style===5||style===9?0xafd9db:0xffb358)
  }
 });
 if(depth<2.9||span<12.2)return;
 // The spine of the kitchen garden runs between the doorway and the lanes.
 const mid=edge+depth+2.376;
 let end=min(half-1.06,26.36);
 while(end>3&&(!good(end,mid+.991)||!good(-end,mid+.991)))end-=1;
 if(end>3)pad(0,mid,2*end,2.161,0x827565,'tile',0,.022)
}
function thresholdCourts(){
 const old=random;random=rng(3816);
 for(let i of [1,3]){
  const a=estate.get('H'+i),b=estate.get('H'+(i+1));
  const mid=(a.x+b.x)*.5,axis=(a.z+b.z)*.5;
  // The two long wings are staggered. Preserve both ends of the buildings.
  const west=a.x-a.w*.5-6.6,east=b.x+b.w*.5+6.7;
  const z1=a.z+a.d/2+a.wings[0].len+5.12,z2=b.z-b.d/2-b.wings[0].len-5.12;
  pavement([[west,z1],[a.x-12.82,z1],[mid,axis],[b.x+12.82,z2],[east,z2]],5.78);
  pavement([[a.x,a.z+47.33],[a.x,z1],[mid,axis],[b.x,z2],[b.x,b.z-47.33]],5.44);
  pad(mid,axis,21.89,16.417,0x887e71,'tile',0,.025);
  for(const s of [-1,1]){
   const team=s===1?b:a,[iron,cap,trim,flag,gem,tone]=guild[team.index];
   onPlan(team,()=>{
    const end=team.d*.5+team.wings[0].len;
    pad(-team.w*.5+8.23,end+1.68,16.43,3.32,tone,'tile',0,.026);
    const shortEnd=team.d*.5+team.wings[1].len;
    pad(team.w*.5-8.23,shortEnd+1.36,16.43,2.72,tone,'tile',0,.026);
    // Continuous channels of inlaid stone extend the zigzag of the courtyard.
    for(let side of [-1,1]){
     pad(15.218*side,32.489,.337,38.786,cap,1,0,.032);
     for(let j=0;j<4;j++){
      const z=18.283+8.757*j;
      pad(15.218*side,z,1.261,1.261,iron,1,PI/4,.033);
      near(109,()=>{
       box(15.218*side,.053,z,.577,.019,.577,trim,29,PI/4);
       box(15.218*side,.066,z,.493,.014,.493,cap,29,PI/4)
      })
     }
    }
    for(const x of [-21.985,21.985]){
     const z=47.96;
     const p=xyz(x,0,z);if(buildingAt(p,1.571))continue;
     near(180,()=>{
      cyl(x,.202,z,1.09,.365,tone,1,12,.86);
      cyl(x,.396,z,.96,.085,cap,29,12);
      cyl(x,.455,z,.824,.061,0x433629,3,12);
      for(let i=0;i<12;i++){
       const A=i*2.4;
       quill(x+.427*sin(A),.491,z+.427*cos(A),.199+rd(0,.192),rd(.427,1.607),.147,i%5?flag:trim,rd(-.37,.441),.341,A,2)
      }
      for(let a of [-1,1])lamp(x+a*1.72,z,3.717,0xffb454)
     })
    }
   });
   frame(mid,axis,0,()=>{
    const X=s*8.41,Z=s*6.39;
    lamp(X,Z,4.81,0xffad45);lamp(X+1.964*s,Z,3.63,gem);
    bench(-X*.577,-Z-.791*s,PI*(s===1?0:1));
    for(let j=0;j<5;j++){
     let t=j*.761;
     box(X-t*s,.056,Z,.129,.048,.237,trim,29,PI/4)
    }
   })
  }
  for(let j=0;j<3;j++)ring(mid,.064,axis,3.158+.228*j,.0082,j===1?0xb7946d:0x39312e,29,PI/2,0,0,52);
  for(let j=0;j<8;j++){
   let a=TAU*j/8+.22;
   box(mid+2.67*sin(a),.049,axis+2.67*cos(a),.131,.022,.329,j%2?0xb38d61:0x423a36,29,a+PI/4)
  }
 }
 random=old
}


// ---- 11-depths.js ----
// Fictional subgrade routes. The distance field is shared by the floor,
// marching contours, HUD and navigation. Crossings form open intersections.
const tunnelPaths=[],tunnelCells=new Map(),cavernDoors=[],deepR=1.1;
function tunnelCell(x,z){
 const k=x*4096+z;
 let b=tunnelCells.get(k);
 if(!b)tunnelCells.set(k,b={x,z,sdf:new Float32Array(17*17).fill(-20)});
 return b
}
function tunnelField(x,z){
 const X=x/deepR,Z=z/deepR,i=floor(X/16),k=floor(Z/16),cell=tunnelCells.get(i*4096+k);
 if(!cell)return -20;
 const u=X-i*16,v=Z-k*16,du=u-floor(u),dv=v-floor(v),j=floor(u)+floor(v)*17,a=cell.sdf;
 return mix(mix(a[j],a[j+1],du),mix(a[j+17],a[j+18],du),dv)
}
function passage(coords,width=5.48){
 let path=new T.CatmullRomCurve3(coords.map(([x,z,w])=>V(x,(w||width)/2,z)),false);
 const samples=path.getSpacedPoints(max(7,ceilN(path.getLength()/1.19)));
 for(let j=0;j<samples.length;j++){
  const p=samples[j],r=p.y+2.5;
  for(let i=floor((p.x-r)/deepR/16);i<=floor((p.x+r)/deepR/16);i++)for(let k=floor((p.z-r)/deepR/16);k<=floor((p.z+r)/deepR/16);k++){
   const b=tunnelCell(i,k).sdf;
   for(let u=max(0,floor((p.x-r)/deepR)-16*i);u<=min(16,ceilN((p.x+r)/deepR)-16*i);u++){
    let dx=(16*i+u)*deepR-p.x;
    for(let v=max(0,floor((p.z-r)/deepR)-16*k);v<=min(16,ceilN((p.z+r)/deepR)-16*k);v++){
     let dz=(16*k+v)*deepR-p.z;
     let a=17*v+u;
     b[a]=max(b[a],p.y-sqrt(dx*dx+dz*dz))
    }
   }
  }
 }
 tunnelPaths.push(samples)
}
function branchAtlas(){
 function from(id,pts){
  let b=estate.get(id),p=globalAt(b,0,b.d/2,-6),q=globalAt(b,0,b.d/2+4.42,-6);
  cavernDoors.push({id,b,p});
  passage([[p.x,p.z,4.57],[q.x,q.z,4.36],...pts])
 }
 from('H1',[[442,-365],[433,-349,7],[415,-350],[395,-369],[380,-365,11],[358,-373],[346,-385],[324,-384,23]]);
 from('H2',[[471,-308],[459,-321],[463,-338,8],[445,-350],[433,-349]]);
 from('H3',[[443,-209],[451,-197],[479,-194,10],[482,-179],[473,-165],[452,-169,7],[440,-155]]);
 from('H4',[[468,-136],[457,-150],[440,-155],[415,-174],[396,-160,12],[382,-170],[391,-197],[369,-213,7],[354,-201],[326,-217]]);
 from('H5',[[337,-249],[331,-238],[326,-217,11],[310,-214],[296,-232],[277,-236],[273,-268,8],[281,-296],[269,-310],[276,-337],[298,-354],[324,-384,22]]);
 from('H6',[[246,-398],[263,-382,9],[279,-396],[301,-387],[324,-384,23]]);
 passage([[469,-308],[482,-308],[498,-327,7],[510,-298],[537,-288],[534,-263],[517,-231],[531,-218],[523,-192],[499,-207],[479,-194]]);
 passage([[510,-298],[513,-316],[529,-319],[540,-338],[536,-353,7]]);
 passage([[277,-237],[249,-234],[238,-248],[220,-245],[210,-219],[223,-213,11]]);
 passage([[380,-365],[394,-339],[379,-318],[390,-296],[385,-278,9],[393,-250],[385,-231],[369,-213]]);
 passage([[382,-318],[412,-319],[423,-302,7]]);
 passage([[385,-278],[403,-267],[398,-248],[411,-225],[412,-202],[439,-196],[450,-197]]);
 passage([[452,-169],[439,-179],[423,-175],[417,-182,7]]);
 passage([[395,-160],[410,-142],[397,-126],[415,-104,8]]);
 passage([[279,-395],[270,-365],[245,-348],[254,-334],[276,-337]]);
 passage([[245,-348],[225,-365],[216,-360],[211,-340,7]]);
 passage([[324,-384,21],[340,-401],[330,-419],[309,-432,11],[292,-453],[306,-465,6]]);
 passage([[330,-419],[357,-423],[371,-406],[366,-391],[379,-365]]);
 passage([[263,-381],[240,-385],[221,-379],[213,-395],[185,-394,9]]);
 passage([[297,-355],[309,-349],[319,-327],[333,-328,7]]);
 passage([[390,-197],[410,-200]]);
 from('E12',[[-97,-155,7],[-119,-144],[-138,-113,8],[-128,-81],[-102,-71],[-87,-42],[-87,39]]);
 from('E11',[[-201,-79,6],[-173,-69],[-138,-113]]);
 passage([[-119,-144],[-102,-122],[-79,-129],[-54,-104],[-49,-94,8]]);
 from('C19',[[-352,421],[-342,427],[-340,443,8],[-351,457],[-375,452],[-386,432],[-399,422,8],[-411,393],[-392,377],[-386,361,7]]);
 passage([[-342,427],[-320,420],[-311,427],[-296,428,8]]);
 passage([[-352,457],[-321,467],[-309,451],[-311,427]]);
 passage([[-386,431],[-419,435],[-421,458,10]]);
 // A collapsed transit gallery under the two watercourses. No warps.
 passage([[-386,361],[-356,348],[-335,305,12],[-308,312],[-282,300],[-274,248],[-232,229],[-215,184,10],[-177,146],[-158,120],[-156,89],[-127,81],[-87,39],[-61,31,9],[1,-6,14],[8,-31],[40,-47],[45,-63],[97,-99,8],[132,-148],[145,-158],[142,-198],[180,-229,10],[210,-219]],5.1);
 passage([[-335,305],[-360,280],[-347,259],[-310,246],[-296,210,7]]);
 passage([[-232,229],[-210,259],[-182,266],[-165,248,7]]);
 passage([[-177,146],[-195,99],[-170,74],[-156,89]]);
 passage([[-62,31],[-65,9],[-53,-2],[-45,-33],[-29,-52,8],[-20,-35],[8,-31]]);
 passage([[97,-99],[117,-87],[131,-62],[157,-67,9]]);
 passage([[180,-229],[166,-261],[185,-283,8],[212,-268],[238,-248]])
}
function tunnelSkins(){
 const floorY=-6.016,H=4.37;
 const sinks=buildings.filter(b=>b.basement);
 for(let c of tunnelCells.values()){
  let v=[],idx=[],wv=[],wi=[];
  const ox=c.x*16*deepR,oz=c.z*16*deepR;
  function contour(p,q){
   let x=(p[0]+q[0])/2,z=(p[1]+q[1])/2;
   if(sinks.some(b=>boundsB(b,x,z,.45)))return;
   let k=wv.length/3;
   for(let t of [p,q]){
    let a=sin(t[0]*2.41+t[1]*1.06),b=cos(t[0]*1.16-t[1]*2.7);
    for(let y of [-.24,.44,2.96,H+.24])wv.push(t[0]+.121*a*sin(y),floorY+y,t[1]+.127*b*sin(y))
   }
   for(let j=0;j<3;j++){let t=k+j;wi.push(t,t+4,t+1,t+1,t+4,t+5)}
  }
  for(let i=0;i<16;i++)for(let j=0;j<16;j++){
   let n=i+j*17,s=c.sdf,a=[s[n],s[n+1],s[n+18],s[n+17]];
   if(max(...a)<0)continue;
   let x=ox+i*deepR,z=oz+j*deepR,X=x+deepR,Z=z+deepR;
   let p=[[x,z],[X,z],[X,Z],[x,Z]],found=[];
   const k=v.length/3;
   for(let y of [floorY,floorY+H])for(let u of p)v.push(u[0],y,u[1]);
   idx.push(k,k+2,k+1,k,k+3,k+2,k+4,k+5,k+6,k+4,k+6,k+7);
   for(let r=0;r<4;r++){
    let t=(r+1)%4;if((a[t]<0)===(a[r]<0))continue;
    let f=a[r]/(a[r]-a[t]);found.push([mix(p[r][0],p[t][0],f),mix(p[r][1],p[t][1],f)])
   }
   for(let h=0;h+1<found.length;h+=2)contour(found[h],found[h+1])
  }
  if(v.length)solid(polygonGeo(v,idx),0x655951,'stone');
  if(wv.length)solid(polygonGeo(wv,wi),0x756550,'stone')
 }
}


// ---- 11-subterrane.js ----
function lowerVault(){
 branchAtlas();tunnelSkins();
 for(let path of tunnelPaths){
  const end=path.length-1;
  for(let i=3;i<end-1;i+=6){
   let p=path[i],v=path[i+1].clone().sub(path[i-1]),w=p.y,a=atan2(v.x,v.z);
   if(buildings.some(b=>b.basement&&boundsB(b,p.x,p.z,.87)))continue;
   frame(p.x,p.z,a,()=>{
    for(let s of [-1,1]){
     let u=w-.24;
     if(tunnelField(xyz(s*(u+.64),0,0).x,xyz(s*(u+.64),0,0).z)>.31)continue;
     box(s*u,1.622,0,.248,3.264,.247,0x645548,'metal');
     line([s*u,3.24,0],[s*(u-.926),4.194,0],.267,.226,0x56483c);
     for(let y of [.29,1.02,2.84])box(s*u,y,0,.327,.1,.312,bronze,'metal');
     if(s===-1&&i%12===3){
      box(s*(u-.136),2.18,0,.188,.59,.313,0x421e15,'metal');
      box(s*(u-.302),2.22,0,.169,.47,.229,0xffa143,'lit');
      glow(s*(u-.512),2.24,0,4.09,0xff8f43,.66)
     }
     if(choose(.23))debris(s*u,.363,1.47,12)
    }
    box(0,4.126,0,w*2,.198,.237,0x58463e,'metal');
    if(i%24===3){
     box(0,3.91,0,1.31,.186,.331,oil,'metal');
     box(0,3.783,0,1.13,.065,.128,0x99b9b2,'lit');
     glow(0,3.34,0,3.69,0x69b1ad,.734)
    }
    if(dist(p,TREE)<94||choose(.088)){
     snare([[-w,3.47,0],[-w*.61,4.11,-.743],[.41,3.743,.45],[w*.72,3.27,.31],[w*.93,2.43,-.42],[w*.861,.233,1.24]],rd(.143,.641),coal,true,3);
     if(choose(.62))dangling(rd(-1.1,1.36),3.81,0,rd(.39,1.16))
    }
   },-6)
  }
  for(let i=0;i<end-2;i+=3){
   const p=path[i],q=path[min(end,i+3)];
   for(let j=0;j<2;j++){
    let y=-2.234-j*.133;
    rod([p.x+.66*j,y,p.z-.796],[q.x+.66*j,y,q.z-.796],j===0?.096:.197,j?0x574135:0x574f49,'metal',1,7)
   }
  }
 }
 frame(324,-384,0,()=>{
  for(let k=0;k<16;k++){
   let a=k*2.399966;
   frame(0,0,a,()=>{
    snare([[.01,5.38,.36],[1.93,4.044,3.18],[.41,3.61,6.38],[-2.6,3.046,8.73],[-1.46,1.667,9.194],[.21,.22,10.12],[2.65,-.36,8.42]],rd(.484,1.13),0x483123,true,6);
    for(let j=0;j<5;j++){
     const x=rd(-.8,.8),y=rd(.09,.424),z=rd(6,8.7),h=rd(.51,2.73),r=rd(.073,.21),a=rd(0,TAU);
     const c=[0xddb265,0x8a5936,0xf4ba61,0xb08255,0xd9a463][(k+j)%5];
     crystal(x,.046,z,h,r*1.112,c,a,.39);
     oval(x,.031,z,r*1.98,y*.432,r*1.825,0x54392e,'stone',a,.11,.21,1);
     for(let s of [-1,1])
      crystal(x+s*r,.061,z+.118,h*(.212+.081*s+.091*cos(k)),r*.624,tint(c,.821),a+.83*s,.57)
    }
    if(k%3===1)glow(0,1.641,7.13,4.8,0xffa633,.49)
   })
  }
  for(let k=0;k<8;k++){
   let a=k*TAU/8;
   snare([[sin(a)*1.3,5.59,cos(a)*1.5],[sin(a)*1.64,2.21,cos(a)*1.3],[sin(a)*2.6,.48,cos(a)*2.14],[sin(a)*3.84,0,cos(a)*3.691]],.846,darkBark,true)
  }
  block(0,0,3.47,3.42,0,4.3);
  ember('root','长明树 · 根室',1.03,4.93);
  note('rootword','挂在根上的校徽',-1.71,-4.62,'珐琅和木头长在了一起。最细的那条根里，有一整排窗子正逐层亮起来。');
  site('root','长明树 · 根室',0,0,10.51,'','cellar')
 },-6);
 for(let [x,z,title,story] of [
  [536,-353,'结晶封死的闸门','薄薄的结晶后面，水正向高处流。'],[223,-213,'丢失的扳手','柄上刻了一个日期。恰好是你来学校的那一年。'],
  [415,-104,'空药箱','里面有四株小小的苔藓，一人占了一个角。'],[-421,458,'送餐单','最后一份盒饭没有收件人，地址只写了地下一层。'],
  [306,-465,'钟乳石的年龄','学生的测量结果每天都不同。每过一天，石头年轻一年。'],[1,-6,'路牌','一块压在砖下的铜牌，一面朝向食堂，另一面朝向树根。'],
  [-296,210,'旧地图','每条支路上都画着向外的箭头。'],[157,-67,'回声','你屏住呼吸。这里还有另一个人的呼吸声。']
 ]){
  note('dead'+x,title,x,z,story,-6);cluster(x+1.24,z,2.91,0x83bfb2,-6);
  glow(x, -4.81,z,4.13,0x74b9d9,.69)
 }
 ember('cross','地下 · 旧水道',-1.164,-7.38,-6);
 poi('echo','lost','水道中的回声',344,-400,'我以为沿着水管就能出去。后来我发现，所有水管都有了年轮。',-5.94,{style:4})
}


// ---- 15-entry.js ----
const trailheads=[
 ['south','一号门','南广场与理学楼之间的水桥',()=>[spawn,0,-.107]],
 ['A1','A1 行政楼','从南广场望向东门与铜铸穹拱',()=>{let b=estate.get('A1');return [globalAt(b,-.421,b.d*.5+20.41,.08),-PI/2,-.159]}],
 ['H6','H6 实验实训楼','书院北侧的考场与走廊'],
 ['science','理学楼南廊','穿过一层架空区，进入学术环',()=>[V(-4.4,.08,259.76),0,-.099]],
 ['E0','学术会堂','走过放射状林径，前往会堂',()=>[V(-18,.09,-26.8),1.622,-.052]],
 ['ET','观景塔','电梯停靠三个观景层',()=>[V(towerX,.091,towerZ+14.55),0,-.177]],
 ['H1','H1 秋之院','庭院、宿舍与地下一层',()=>[globalAt(estate.get('H1'),0,47.95,.077),-.011,-.133]],
 ['tree','长明树','从树南侧走向根系与记录者',()=>[TREE.clone().add(V(-.43,.08,38.52)),.056,-.461]],
 ['east','书院东门','迎新处，紧邻春之院和夏之院',()=>[ENTRY.clone().add(V(9.7,0,.04)),-1.57,.033]],
 ['H5','H5 书院食堂','地上三层与地下一层'],
 ['C1','C1 公寓','十五层的生活区宿舍'],
 ['F12','F12 公寓','西北生活区与食堂'],
 ['C19','C19 风味食堂','一层与负一层'],
 ['A3','A3 学术交流中心','椭圆形塔楼，十七层与天台'],
 ['E12','E12 图书中心','主入口、露台和阅览室'],
 ['J1','J1 综合体育馆','东侧运动区'],
 ['E1','E1 工学院','四层实验室，二层可通行至 E2']
];
function trailMenu(){
 panel('trail','Y U N G U　 /　 I T I N E R A R I E S','选择出发地',
 '<div class="trailheads">'+trailheads.map(([id,t,d])=>btn('startAt:'+id,t+'<small>'+d+'</small>')).join('')+'</div><p class="muted">从选定地标附近出发，保留已有手记和余烬。进入楼栋后可用楼梯或电梯上下楼。</p>','wide')
}
function beginAt(id){
 const t=trailheads.find(q=>q[0]===id);if(!t)return;
 wasHome=false;hideMenus();phase='play';save.born=true;recalc(true);clearArena(true);writeSave();initSound();controlHint=clockTime+7;
 let point,a,pitch;
 if(t[3])[point,a,pitch]=t[3]();
 else{
  const b=estate.get(id);
  point=globalAt(b,0,b.d*.5+7.27,.08);a=-b.a;pitch=-.022
 }
 relocate(point,0,a);player.pitch=pitch;followCam(0,true);requestLook();sound('fire');
 lastTick=performance.now()
}


// ---- 10-people.js ----
function joint(parent,x=0,y=0,z=0){
 const o=new T.Group();o.position.set(x,y,z);parent.add(o);return o
}
function part(g,geo,x,y,z,w,h,d,c,m='cloth',rx=0,ry=0,rz=0){
 const o=solid(geo,c,m,g);o.position.set(x,y,z);o.scale.set(w,h,d);o.rotation.set(rx,ry,rz);return o
}
function shape(g,x,y,z,w,h,d,c,m='cloth',rx=0,ry=0,rz=0,seg=1){
 return part(g,orb(seg),x,y,z,w,h,d,c,m,rx,ry,rz)
}
function wrapPart(g,x,y,z,w,h,d,c,m='metal',ratio=.87,rx=0,rz=0){
 return part(g,cylinder(14,ratio),x,y,z,w,h,d,c,m,rx,0,rz)
}
function strip(g,a,b,r,c,m='metal',f=.81){
 let p=V(...a),v=V(...b).sub(p);p.addScaledVector(v,.5);
 const o=part(g,cylinder(6,f),p.x,p.y,p.z,r,v.length(),r,c,m);
 o.quaternion.setFromUnitVectors(up,v.normalize());return o
}
function profile(rings,n=22){
 let v=[],ix=[],uv=[];
 for(let i=0;i<rings.length;i++)for(let j=0;j<=n;j++){
  let [y,x,z,f=0]=rings[i],a=j*TAU/n;
  v.push(sin(a)*x,y,f+cos(a)*z);uv.push(j/n,i/rings.length);
  let k=i*(n+1)+j;if(j&&i)ix.push(k-n-2,k-n-1,k,k-n-2,k,k-1)
 }
 return polygonGeo(v,ix,uv)
}
let personMat,combMat;
function figureMaterials(){
 if(!personMat){
  const vs='attribute vec3 partColor;attribute float partKind;\n'+solidVS.replace('vC=base;vK=surfaceID;','vC=partColor;vK=partKind;');
  personMat=new T.ShaderMaterial({vertexShader:vs,fragmentShader:solidFS,defines:{FIGURE:1},uniforms:U,side:T.DoubleSide})
 }
  combMat??=new T.ShaderMaterial({vertexShader:personMat.vertexShader,fragmentShader:solidFS,defines:{FIGURE:1,COMBED:1},uniforms:U,side:T.DoubleSide});
}
function mergeRigid(g){
 const groups=[],objects=[];
 for(const o of g.children)if(o.isGroup)groups.push(o);else if(o.isMesh&&!o.userData.movable)objects.push(o);
 groups.forEach(mergeRigid);if(!objects.length)return;
 let p=[],n=[],colors=[],kinds=[],ix=[],reduced=g.name==='发束'?[]:null;
 const fibers=reduced?new Float32Array(objects.reduce((a,b)=>a+b.geometry.attributes.position.count,0)*4):null;
 for(const o of objects){
  o.updateMatrix();let geo=o.geometry,A=geo.attributes.position,B=geo.attributes.normal;
  const col=o.material.uniforms.base.value.toArray(),k=o.material.uniforms.surfaceID.value;
  const nm=new T.Matrix3().getNormalMatrix(o.matrix),j=p.length/3;
  for(let i=0;i<A.count;i++){
   p.push(...V().fromBufferAttribute(A,i).applyMatrix4(o.matrix).toArray());
   n.push(...V().fromBufferAttribute(B,i).applyNormalMatrix(nm).toArray());colors.push(...col);kinds.push(k)
  }
  if(reduced){
   const hair=geo.userData.fibers;
   if(hair)fibers.set(hair,j*4);
   else for(let i=0;i<A.count;i++){
    const k=(j+i)*4;
    fibers[k]=.018;fibers[k+1]=.644;fibers[k+2]=.766;fibers[k+3]=A.getX(i)*47.
   }
   for(let t of geo.userData.strands??geo.index?.array??[])reduced.push(t+j)
  }
  if(geo.index)for(let t of geo.index.array)ix.push(t+j);else for(let i=0;i<A.count;i++)ix.push(i+j);
  g.remove(o)
 }
 figureMaterials();
 let geo=new T.BufferGeometry();geo.setIndex(ix);
 for(let [attr,arr,size] of [['position',p,3],['normal',n,3],['partColor',colors,3],['partKind',kinds,1]])geo.setAttribute(attr,new T.Float32BufferAttribute(arr,size));
 if(reduced){
  geo.setAttribute('fiber',new T.BufferAttribute(fibers,4))
 }
 const mesh=new T.Mesh(geo,reduced?combMat:personMat);
 if(reduced)dressIndices(mesh,reduced);g.add(mesh)
}
function person(style=-1){
 if(style===-1)return travelerRig();
 const main=style===-1,boss=style===-2,armour=style<0;
 const g=joint(actors),body=joint(g,0,.94),chest=joint(body),head=joint(chest,0,main?.745:.717,-.015),limbs=[];
 const sil=0x3b4046,steel=0x52515a,gold=0xc6a363,mid=0x33292a,skin=style===1?0xb4876b:0xd2a284,hair=style===1?0x949083:0x231d21;
 const coat=armour?(boss?0x433330:0x32323e):[0x748971,0x796e61,0xa6693e,0x435362,0x858995][style];
 let cape=null;
 part(chest,G('body',()=>profile([[-.095,.157,.128],[.05,.161,.13],[.17,.143,.107],[.34,.204,.153],[.47,.216,.139],[.526,.174,.099],[.555,.088,.088]])),0,0,0,1,1,1,coat);
 if(main)loft(chest,(u,v)=>{
  let a=TAU*u,r=.057+.017*pow(1-v,3)+.004*cos(2*a+1.43*v)+.004*sin(5*a+.92*v);
  return [r*sin(a),.506+v*.215,.003+(r+.004)*cos(a)-v*.009]
 },0x815848,SKIN,49,17);
 else wrapPart(chest,0,.564,0,.082,.147,.084,skin,'raw',.87);
 wrapPart(chest,0,.512,0,.189,.11,.15,armour?0x5d2c33:0xddd4bc,'cloth',.73,.19);
 if(main)pilgrimHead(head);
 else{
 part(head,G('face',()=>profile([[-.135,.038,.07,-.042],[-.112,.074,.085,-.024],[-.05,.096,.105,-.009],[.023,.102,.106,0],[.083,.099,.105,.012],[.122,.071,.081,.016],[.142,.014,.014]],20)),0,0,0,1,1,1,skin,'raw');
 shape(head,0,.066,.023,.112,.109,.111,hair,'cloth',0,0,0,3);
 shape(head,0,-.033,-.113,.016,.032,.021,skin,'raw',-.32);
 shape(head,0,-.078,-.105,.031,.005,.008,0x704438);
 for(let s of [-1,1]){
  shape(head,s*.096,-.03,.003,.018,.036,.021,skin);
  shape(head,s*.042,-.006,-.101,.021,.007,.009,0xdfc7ae);
  shape(head,s*.04,-.005,-.108,.009,.009,.005,0x271e1d);
  shape(head,s*.043,.013,-.104,.029,.006,.007,hair,'cloth',0,0,.12*s);
  for(let j=0;j<(armour?0:4);j++){
   let a=.32+j*.267;shape(head,s*.093*sin(a),.049+rd(-.02,.04),-.096*cos(a),.033,rd(.067,.10),.03,tint(hair,rd(.88,1.54)),'cloth',-.3*cos(a),.18,-s*.44)
  }
 }
 }
 if(armour){
  regalia(chest,head,boss,hair);cape=halfMantle(chest,boss)
 }else{
  strip(chest,[-.082,.49,-.09],[0,.248,-.154],.009,0x403c37);
  strip(chest,[.081,.49,-.09],[0,.248,-.154],.009,0x403c37);
  part(chest,cube(),0,.222,-.155,.076,.107,.01,0xf2debd,'cloth');
  if(style===0||style===4)part(chest,cube(),0,.263,.17,.32,.41,.158,0x423837,'cloth');
  if(style===3)shape(head,0,.116,-.03,.133,.09,.161,0xd19034);
  if(style===1||style===4)wrapPart(chest,0,-.14,.012,.256,.38,.194,coat,'cloth',.72)
 }
 for(let s of [-1,1]){
  const hip=joint(body,.105*s,.006,0),knee=joint(hip,0,-.441),arm=joint(chest,.223*s,.447),elbow=joint(arm,.017*s,-.306),hand=joint(elbow,0,-.277);
  limbs.push({s,hip,knee,arm,elbow,hand});
  shape(hip,0,-.197,0,.099,.263,.117,0x382f31);
  shape(knee,0,-.164,.014,.079,.231,.089,mid);
  shape(knee,0,-.368,-.037,.082,.095,.144,mid);
  shape(knee,0,-.399,-.056,.088,.063,.162,0x231e1f);
  shape(arm,.013*s,-.141,0,.076,.192,.081,coat);
  shape(elbow,0,-.127,0,.063,.163,.076,coat);
  shape(hand,0,-.034,0,.048,.073,.055,armour?mid:skin);
  shape(hand,-.034*s,-.029,-.032,.021,.044,.022,armour?steel:skin);
  if(armour)brigandine(limbs.at(-1),boss);
 }
 if(boss){keeperCrown(head,chest);g.scale.setScalar(1.78)}
 mergeRigid(g);
 const shade=shadowPlane(boss?2.7:1.52,boss?1.88:1.12,.69);
 return {g,body,chest,head,limbs,cape,shade,style}
}
function animatePerson(obj,t,m=0,run=0,jump=0,roll=0,cast=0,aim=0){
 const {g,body,chest,head,limbs,cape,shade,style}=obj,breathe=sin(clockTime*2.15+style*1.2);
 const curling=sin(roll*PI);
 const stride=.54+.37*run;
 if(g.visible&&!obj.triangles){obj.triangles=0;g.traverseVisible(o=>{if(o.isMesh)obj.triangles+=(o.geometry.userData.sculpt?.count||o.geometry.index?.count||o.geometry.attributes.position.count)/3})}
 body.position.y=.94+.009*breathe-.041*m*abs(cos(t))-.22*curling;
 body.rotation.x=-roll*TAU;
 chest.rotation.x=-.06*m-.19*run+.014*breathe-.41*curling;
 chest.rotation.y=-.13*m*cos(t)+cast*.44;
 head.rotation.y=aim+.044*sin(clockTime*.83);head.rotation.x=.056*run-.033*breathe;
 for(let {s,hip,knee,arm,elbow} of limbs){
  let b=cos(t)*s,pass=sin(t)*s;
  arm.rotation.y=elbow.rotation.y=elbow.rotation.z=0;
  hip.rotation.x=.061+m*(b*stride+.12)-.11*run+(s===-1?.99:.17)*jump+curling*1.13;
  hip.rotation.z=.041*s;
  knee.rotation.x=-.1-m*(.22+max(0,pass)*(.65+.61*run))-jump*.84-curling*1.36;
  arm.rotation.x=-.142-m*b*(.47+.28*run)-.22*run+cast*1.41+curling*.45;
  arm.rotation.z=s*(.148+.04*breathe+.11*run+.61*jump+.93*cast);
  elbow.rotation.x=.31+.57*run+.16*m+.44*curling+(style===0?.67:0)
 }
 const articulated=!!limbs[0].ankle;
 if(articulated)footwork(obj,t,m,run,jump,roll,breathe);
 if(obj.prop){
  const tall=[1,2,6].includes(obj.weapon);
  obj.prop.rotation.set(tall?-.32:-1.94,.18,-.21);
  const limb=limbs[1];limb.elbow.rotation.x-=tall?.49:.27;limb.arm.rotation.z+=.076;
  if(typeof actionPose==='function')actionPose(obj)
 }
 if(cape)cape(clockTime,m*.69+.3*run,jump,articulated?tuckAmount(roll):0);
 if(articulated)finishPosture(obj,roll);
 shade.position.copy(g.position);shade.position.y+=.106;shade.rotation.order='YXZ';shade.rotation.y=g.rotation.y
}



// ---- 11-vfx.js ----
let motes,ash,guardian,guideRay;
const NPCs=[],activeMarks=[];
function createActors(){
 hero=person(-1);
 guardian={...person(-2),home:ENTRY.clone(),hp:180,cd:0,wind:0,hit:0,active:false,blast:null,raised:false};
 guardian.g.position.copy(guardian.home);
 guardian.g.rotation.y=PI*1.51;
 guardian.field=joint(actors);
 for(let i=0;i<3;i++){
  const r=part(guardian.field,hoop(.039,56),0,0,0,1.69,1.69,1.69,i===0?0xff8855:BRASS,i===0?'lit':'metal',PI/2+i*.32);
  r.rotation.y=i
 }
 guardian.warning=part(effects,hoop(.011,80),0,0,0,1,1,1,0xff8047,'lit',PI/2);
 setUpArena();
 for(let p of points){
  if(p.type==='talk'||p.type==='echo'){
   const a=person(p.style);a.g.position.copy(p.pos);a.g.rotation.y=p.facing??PI;
   a.p=p;a.g.scale.setScalar(.9+rd(0,.09));NPCs.push(a)
  }
  if(!['page','ember','talk','lift','hatch','cache'].includes(p.type))continue;
  const g=joint(effects);g.position.copy(p.pos);
  let c=p.type==='ember'?0xffcb68:p.type==='page'?0xa2fbfa:p.type==='cache'?p.id[0]==='j'?0x78e9f2:0xe6a2ff:0xffda91;
  const core=joint(g),m={p,g,core};activeMarks.push(m);
  if(p.type==='ember'){
   core.position.y=1.45;
   m.pieces=joint(core);
   for(let side of [-1,1]){
    part(m.pieces,cylinder(6,0),0,.292*side,0,.244,.584,.244,side===1?0xffedba:c,'gem',side===1?0:PI);
    for(let i=0;i<4;i++){
     let a=i*TAU/4;shape(m.pieces,.38*cos(a),.21*side,.38*sin(a),.046,.128,.062,0xffe0a5,'lit',.14,a,.19,0)
    }
   }
   m.halo=joint(core);m.halo2=joint(core);
   for(let j=0;j<3;j++){
    let a=j*TAU/3;
    part(m.halo,G('arc1',()=>arcStrip(.89,.091,.085,.22,1.73,22)),0,0,0,1,1,1,0xb38c58,'metal',0,0,a);
    part(m.halo,G('arc2',()=>arcStrip(.951,.016,.016,.22,1.92,22)),0,0,0,1,1,1,GOLD,'lit',0,0,a);
    part(m.halo2,G('arc3',()=>arcStrip(1.14,.062,.058,.44,1.54,22)),0,0,0,1,1,1,0xbe935c,'metal',0,0,a)
   }
   m.light=sprite(2.95,c,.63,core);
   m.rise=sprite(1.2,0xffedac,.72,core);m.rise.position.y=.13;
   m.base=part(g,hoop(.017,48),0,.117,0,.99,.99,.99,0xffdc77,'lit',PI/2)
  }else if(p.type==='cache'){
   core.position.y=.93;
   const journal=p.id[0]==='j';
   if(journal){
    part(core,cube(),0,0,0,.319,.439,.077,0x293a47,HIDE,0,0,.027);
    part(core,cube(),0,0,0,.311,.426,.057,0xe7c488,QUILT);
    for(let s of [-1,1]){
     part(core,hoop(.036,6),0,0,s*.043,.114,.132,.124,c,'lit',0,0,.48);
     for(let j of [-1,1])part(core,cube(),0,j*.182,s*.043,.316,.021,.012,brassA,PLATE)
    }
   }else{
    for(let j of [-1,1])part(core,cylinder(6,.03),0,.152*j,0,.198,.31,.198,j>0?0xc791da:0x603e6b,'gem',j<0?PI:0)
   }
   for(let s of [-1,1]){
    part(core,hoop(.02,48),0,0,0,.359,.518,.32,c,'lit',.22,s*.67,.26*s);
    part(g,cylinder(6,1),s*.173,.534,0,.004,.93,.004,c,'lit')
   }
   m.light=sprite(1.83,c,.69,core);
  }else if(p.type==='page'){
   core.position.y=.83;
   part(core,cube(),0,0,0,.3,.394,.049,0xffdb9f,'cloth',0,0,.08);
   for(let side of [-1,1])part(core,hoop(.025,4),0,0,0,.43,.43,.43,c,'lit',0,side*.46);
   m.light=sprite(1.63,c,.72,core)
  }else{
   core.position.y=p.type==='talk'?2.22:1.9;
   part(core,hoop(.098,4),0,0,0,.13,.168,.137,c,'lit')
  }
 }
 const count=1350,pts=[];
 for(let j=0;j<count;j++)pts.push(rd(-21,21),rd(-4,17),rd(-21,21));
 const g=new T.BufferGeometry();g.setAttribute('position',new T.Float32BufferAttribute(pts,3));
 const mat=new T.ShaderMaterial({uniforms:U,vertexShader:`
 uniform float uTime;uniform vec3 walker;varying float op;
 void main(){
  vec3 p=position;float t=uTime*.41;
  p.x+=sin(t+p.z)*.78+t;p.y+=sin(t*1.3+p.x)*.61+t*.71;p.z+=cos(p.x+t)*.82;
  p=mod(p-walker+vec3(21.,4.,21.),vec3(42.,21.,42.))-vec3(21.,4.,21.);
  op=clamp(1.-length(p)*.046,0.,1.)*(.6+.4*sin(position.z*16.+t*4.));
  vec4 v=viewMatrix*vec4(walker+p,1.);gl_Position=projectionMatrix*v;gl_PointSize=clamp(33./(-v.z),1.,8.);
 }`,fragmentShader:`varying float op;void main(){float r=length(gl_PointCoord-.5);gl_FragColor=vec4(1.,.77,.44,op*(1.-smoothstep(.02,.53,r)));}`,blending:T.AdditiveBlending,transparent:true,depthWrite:false});
 motes=new T.Points(g,mat);motes.frustumCulled=false;effects.add(motes);
 guideRay=part(effects,cylinder(6,.2),0,0,0,.094,65,.094,0xfada89,'lit');guideRay.visible=false
}
function visualTick(dt){
 const t=clockTime,P=player.pos;
 for(let m of activeMarks){
  let {p,g,core}=m,d=P.distanceToSquared(p.pos);
  g.visible=(p.area===under?level<0:level===0)&&d<(p.type==='ember'?14000:1120)&&(!save.pages[p.id]||p.type!=='page')&&!(p.type==='cache'&&record().claimed[p.id]);
  if(!g.visible)continue;
  if(m.halo){
   let on=save.fires[p.id];core.position.y=1.44+.12*sin(t*1.79+p.pos.x);
   m.pieces.rotation.y=t*.64;
   m.halo.rotation.set(.31,.33*sin(.5*t),t*.27);m.halo2.rotation.set(1.32,.24,-t*.48);
   m.light.material.opacity=(on?.95:.31)+.08*cos(t*3.1);
   m.base.visible=!!on;m.pieces.scale.setScalar(on?1.19:.91)
  }else{core.position.y+=sin(t*2.1+p.pos.z)*dt*.096;core.rotation.y=t*.84}
 }
 for(let a of NPCs){
  let p=a.p;const d=P.distanceTo(p.pos),v=(p.area===under?level<0:level===0)&&d<61;
  a.g.visible=a.shade.visible=v;
  if(!v)continue;
  let ang=atan2(a.g.position.x-P.x,a.g.position.z-P.z);
  if(d<5&&p.type==='talk')a.g.rotation.y=approachAngle(a.g.rotation.y,ang,3.2,dt);
  animatePerson(a,t,0,0,0,0,0,d<5?clamp(wrap(ang-a.g.rotation.y),-.46,.46):0);
  if(p.type==='echo')a.chest.rotation.x=sin(t*1.5+p.pos.x)*.16-.17
 }
 for(let i=pulses.length-1;i>=0;i--){
  let b=pulses[i];b.t+=dt;
  b.g.scale.setScalar(mix(.18,b.r,smooth(b.t/b.life)));
  b.g.position.y=b.y+sin(b.t/b.life*PI)*.22;
  if(b.t>=b.life){effects.remove(b.g);pulses.splice(i,1)}
 }
 if(pin&&pin.layer===level){
  guideRay.visible=hypot(P.x-pin.x,P.z-pin.z)>9;
  guideRay.position.set(pin.x,level<0?-3.5:32.5,pin.z);guideRay.scale.y=level<0?3:65
 }else guideRay.visible=false
}
function wave(p,r,color,life=.55){
 const g=joint(effects,p.x,p.y+.19,p.z);
 part(g,hoop(.011,56),0,0,0,1,1,1,color,'lit',PI/2);
 part(g,hoop(.005,56),0,.026,0,.89,.89,.89,color,'lit',PI/2);
 g.scale.setScalar(.05);pulses.push({g,t:0,r,life,y:g.position.y})
}



// ---- 12-movement.js ----
const player={pos:V(gateX+1.17,.066,gateZ+32.27),yaw:0,face:0,pitch:.126,zoom:3.92,travel:0,stride:0,speed:0,vel:V(),vy:0,ground:true,hp:100,fp:100,stamina:100,charge:0,hurt:0,roll:0,inv:0,dir:V(0,0,-1),base:.064};
const keys=new Set(),spawn=V(gateX+1.17,.066,gateZ+32.27);
let firstPerson=false,shake=0,camDist=4.5,camHeight=1.5,current=null,nextSpot=null,zoneText='',locationTimer=0,noHUD=false,drag=null,mouseLock=false,lastTap=0,footIndex=0,pin=null,autoLook=false;
function tunnelOK(x,z,r=.31){
 if(tunnelField(x,z)>=r)return true;
 for(let b of buildings)if(b.basement){
  const q=localAt(b,x,z);
  if(abs(q.x)<b.w*.5-.11&&abs(q.z)<b.d*.5-.11)return true
 }
 return false
}
function trackLayer(){
 let p=player.pos,b=buildingAt(p);
 const deep=p.y<-1.07&&(b?.basement||level<0&&tunnelOK(p.x,p.z,-.36));
 if(level!==(deep?-1:0)){
  level=deep?-1:0;mirrorNeeded=true;shadowDirty=true
 }
 // The room geometry remains present during a continuous stair descent.
 under.visible=!!(deep||b?.basement&&p.y<2.6);
 sky.visible=!deep;
 waterMesh.visible=!deep;
 scene.background=deep?nightFloor:null;
 surface.visible=true
}
const nightFloor=new T.Color(.023,.051,.056);
function waterMotion(){
 const p=player;
 const wet=level===0&&p.pos.y<-.669;
 if(wet&&!p.wet)sound('splash');
 p.wet=wet;
 p.swim=p.wet&&p.pos.y<-1.48;
 if(p.wet&&p.ground){
  const q=clockTime*2.876;
  hero.body.position.y+=.043*sin(q);
  if(p.swim){
   const motion=clamp(p.speed*.286);
   hero.body.position.y+=.137;
   hero.body.rotation.x=-.519*motion;
   hero.chest.rotation.x=-.213*motion;
   hero.head.rotation.x=.58*motion;
   for(let {s,arm,elbow,hip,knee} of hero.limbs){
    const t=q*1.33+s*PI/2;
    hip.rotation.x=-.421+.329*cos(t);knee.rotation.x=-.46+.26*sin(t);
    arm.rotation.z=(1.07+.61*sin(t))*s;
    arm.rotation.x=.451+.41*cos(t);elbow.rotation.x=.86-.44*sin(t)
   }
  }
 }
}
function separate(p,r,layer=level){

 for(let j=0;j<2;j++)for(let b of around(p.x,p.z)){
  if(b.closed===false||b.area===under&&layer===0||p.y>=b.hi-.062||p.y+1.728<b.lo+.01)continue;
  let dx=p.x-b.x,dz=p.z-b.z;
  let X=dx*b.ca-dz*b.sa,Z=dx*b.sa+dz*b.ca,px=b.w+r-abs(X),pz=b.d+r-abs(Z);
  if(px<=0||pz<=0)continue;
  let mx=px<pz?(X>=0?px:-px):0,mz=px>=pz?(Z>=0?pz:-pz):0;
  p.x+=mx*b.ca+mz*b.sa;p.z+=-mx*b.sa+mz*b.ca
 }
}
function spireDeck(x,z){return hypot(x-towerX,z-towerZ-5.26)<5.94}
function elevation(x,z,y,layer=level){
 const lower=layer<0,b=buildingAt({x,z,y});
 const ramp=terraceStep(x,z,y);if(ramp!==null)return ramp;
 if(b){
  const stair=stairHeight(b,{x,z},y);
  if(b.kind!=='spire'&&stair!=null)return stair+.055;
  if(b.kind!=='spire'||spireDeck(x,z)){
   let h=b.kind==='library'?terraceHeight(b,localAt(b,x,z),y):b.y[floorHere(b,y)]+.063;
   if(b.basement&&y<-1.05)h=-5.935;
   return h
  }
 }
 if(lower)return -5.934;
 let h=max(-1.763,groundAt(x,z)+.096,gradeAt(x,z)+.055),river=bridgeAt(x,z,.042);
 if(river){
  let v=bridgeH(river,(x-river.x)*river.sa+(z-river.z)*river.ca);
  if(v<y+.41)h=max(h,v+.04)
 }
 if(y>2.66&&isRing(x,z,.05))for(let a of annulusY)if(a<y+.31)h=max(h,a+.063);
 if(y>-.1&&dist({x,z},xz(hallX,hallZ))<46.52)h=max(h,.081);
 if(y>-.1)for(let s of decks){
  if(s.y+.054<=h||s.y>y+.355)continue;
  if(includes(s,x,z,.063))h=max(h,s.y+.052)
 }
 return h
}
function validStep(p,prev){
 if(level<0)return tunnelOK(p.x,p.z);
 // Only the far boundary of the playable district is clipped.
 if(p.x< -564||p.x>577||p.z< -578||p.z>563)return false;
 return true
}
function stepWalk(delta){
 const p=player.pos,old=p.clone();
 p.x+=delta.x;p.z+=delta.z;separate(p,.265);
 if(!validStep(p,old)){
  p.copy(old);p.x+=delta.x;separate(p,.265);
  if(!validStep(p,old)){
   p.copy(old);p.z+=delta.z;separate(p,.265);
   if(!validStep(p,old))p.copy(old)
  }
 }
 return dist(p,old)
}
function movementDir(){
 const a=player.yaw,X=+keys.has('KeyD')-keys.has('KeyA')+touchX,Z=+keys.has('KeyW')-keys.has('KeyS')+touchZ;
 return V(X*cos(a)+Z*sin(a),0,X*sin(a)-Z*cos(a)).normalize()
}
function actionJump(){
 const p=player;if(!canAct()&&!p.swim||ride||duel.attack)return;liftGuard();if(p.ground&&p.stamina>=12&&p.roll<=0){
  p.ground=false;p.vy=p.swim?3.13:6.26;p.stamina-=12;sound('step')
 }
}
function dodge(){
 const p=player;if(phase!=='play'||ride||p.swim||!p.ground||p.roll||p.hurt||p.stamina<23||duel.sip||duel.attack&&!duel.attack.hit)return;
 duel.attack=null;duel.queueFor=0;p.charge=0;liftGuard();duel.lag=.68;learn('roll');
 p.dir=movementDir();if(!p.dir.lengthSq())p.dir.set(sin(p.yaw),0,-cos(p.yaw));
 p.face=atan2(p.dir.x,-p.dir.z);p.roll=.59;p.inv=max(p.inv,vitals.inv);p.stamina-=23;sound('roll')
}
function advance(dt){
 const p=player;
 turnView((+keys.has('ArrowRight')-keys.has('ArrowLeft'))*dt*1.91,(+keys.has('ArrowDown')-keys.has('ArrowUp'))*dt*1.32);
 const alreadyRiding=!!ride;
 stepElevators(dt);updateDoors(dt);fighting(dt);
 if(alreadyRiding){
  hero.g.position.copy(p.pos);hero.g.rotation.y=-p.face;animatePerson(hero,p.stride,p.speed/4.01);
  return
 }
 const v=movementDir(),moving=v.lengthSq()>.01,running=moving&&(runningShift()||touchRun)&&p.stamina>2&&!duel.guard&&!duel.attack&&!duel.sip;
 p.charge=max(0,p.charge-dt);p.hurt=max(0,p.hurt-dt);p.roll=max(0,p.roll-dt);p.inv=max(0,p.inv-dt);
 p.fp=min(vitals.fp,p.fp+dt*(vitals.focus+(save.flags.guardian?5:0)));p.stamina=clamp(p.stamina+dt*(running&&enemies.some(e=>e.active)?-11:p.roll>0||duel.lag>0?0:vitals.breath*(duel.guard?.34:1)),0,vitals.stamina);
 let wanted=p.hurt>0?1.2:duel.attack?1.51:duel.sip?1.26:duel.guard?2.52:keys.has('KeyX')?1.52:running?7.67:3.52;
 if(p.swim)wanted*=.485;else if(p.wet)wanted*=.681;
 if(indoorNow&&p.speed>1&&stairHeight(indoorNow,p.pos,p.pos.y)!=null)wanted=min(wanted,3.85);
 if(p.roll>0)p.vel.copy(p.dir).multiplyScalar(6.97+2.7*sin(p.roll*PI/.59));
 else{
  p.vel.lerp(v.multiplyScalar(wanted),1-exp(-dt*(p.ground?16:6)));
  if(moving&&!duel.guard&&!duel.attack&&!duel.focus)p.face=approachAngle(p.face,atan2(v.x,-v.z),16,dt)
 }
 const stride=stepWalk(p.vel.clone().multiplyScalar(dt));
 const h=elevation(p.pos.x,p.pos.z,p.pos.y);p.base=h;
 if(p.ground&&p.pos.y-h<.47)p.pos.y=h;
 else{
  p.ground=false;p.vy-=dt*14.61;p.pos.y+=p.vy*dt;
  if(p.pos.y<=h){if(p.vy< -10){shake=min(.19,-p.vy*.0051);sound(h<-.63?'splash':'land')}p.ground=true;p.pos.y=h;p.vy=0;sound('step')}
 }
 p.speed=approach(p.speed,stride/dt,11,dt);
 p.travel+=stride;
 const stair=treadFrame(hero),axis=gaitAxis(hero,p.roll);
 p.stride+=min(stride*stepRate(p.speed,stair,axis),dt*PI*(stair?4.56:4.14));
 if(floor(p.stride/PI)!==footIndex&&p.ground&&!p.roll){footIndex=floor(p.stride/PI);sound('step')}
 if(pin&&pin.layer===level&&hypot(p.pos.x-pin.x,p.pos.z-pin.z)<3.25){pin=null;toast('已抵达标记位置')}
 trackLayer();guardianTick(dt);
 const run=clamp((p.speed-3.52)/4.02);
 hero.g.position.copy(p.pos);hero.g.rotation.y=-p.face;
 animatePerson(hero,p.stride,clamp(p.speed/3.9),run,p.ground?0:1,p.roll>0?1-p.roll/.59:0,p.charge>0?sin(p.charge/.68*PI):0);
 hero.shade.position.y=h+.046;hero.chest.rotation.x+=p.hurt*.6;waterMotion()
}
// These volumes shorten only the boom. Near a hanging root or a sculpted
// leaf, prevent the camera from entering the mesh without restricting jumps.
const nearLensGrid=new Map();
function obstructLens(p,r){
 if(p.y>108||p.y< -11)return;
 const radius=r+.147;
 for(let i=floor((p.x-radius)/6);i<=floor((p.x+radius)/6);i++){
  for(let j=floor((p.z-radius)/6);j<=floor((p.z+radius)/6);j++){
   const k=i*2048+j;
   if(!nearLensGrid.has(k))nearLensGrid.set(k,[]);
   nearLensGrid.get(k).push([p.x,p.y,p.z,radius*radius])
  }
 }
}
function cameraFail(p){
 const tests=nearLensGrid.get(floor(p.x/6)*2048+floor(p.z/6));
 if(tests)for(const [x,y,z,r2] of tests)if((p.x-x)**2+(p.y-y)**2+(p.z-z)**2<r2)return true;
 if(level<0&&(!tunnelOK(p.x,p.z,.244)||p.y>-.56&&!indoorNow?.basement))return true;
 if(!level&&player.wet&&p.y<-.413)return true;
 for(let b of around(p.x,p.z)){
  if(b.closed===false||b.area===under&&level===0||b.flag==='rail'||b.lo>p.y+.14||b.hi<p.y-.14)continue;
  if(includes(b,p.x,p.z,.19))return true
 }
 if(indoorNow&&indoorNow.kind!=='spire'&&boundsB(indoorNow,p.x,p.z,.1)){
  if(stairHeight(indoorNow,p,p.y)==null)for(let y of indoorNow.y)if(abs(p.y-y+.06)<.224)return true
 }
 if(p.y>=3.61)for(let s of decks){
  if(p.y<s.y-.54||p.y>s.y+.1)continue;
  if(s.radius?hypot(p.x-s.x,p.z-s.z)<s.radius:includes(s,p.x,p.z,.17))return true
 }
 return false
}
function followCam(dt,snap=false){
 const p=player,a=p.yaw,r=p.pitch;
 const highView=p.base>26&&spireDeck(p.pos.x,p.pos.z);
 const immersive=firstPerson||!!ride||highView||!!closestCar(.19);
 const y=p.pos.y+(immersive?1.745:1.46)+.016*sin(p.stride*2)*clamp(p.speed*.2);
 camHeight=snap||!p.ground?y:approach(camHeight,y,ride?51:24,dt);
 let focus=V(p.pos.x,camHeight,p.pos.z);
 let behind=V(-sin(a)*cos(r),sin(r),cos(a)*cos(r)),t=immersive?.14:p.zoom;
 const w=V();
 for(let d=.19;d<t;d+=.146){
  w.copy(focus).addScaledVector(behind,d);
  if(cameraFail(w)){t=max(.15,d-.155);break}
 }
 if(highView&&t<3.85)t=.15;
 camDist=t<camDist||snap?t:approach(camDist,t,9.5,dt);
 cam.position.copy(focus).addScaledVector(behind,camDist);
 cam.position.y=max(p.pos.y+.32,cam.position.y);if(p.wet)cam.position.y=max(-.464,cam.position.y);
 if(shake>.001)cam.position.y+=sin(clockTime*64)*shake;
 if(r<0||immersive){
  cam.rotation.order='YXZ';cam.rotation.set(-r,-a,0);
 }else cam.lookAt(focus);
 hero.g.visible=camDist>1.29;hero.shade.visible=hero.g.visible&&p.ground&&!p.wet;
 if(guardian.g.visible&&dist(cam.position,guardian.g.position)<camDist&&lineDist(guardian.g.position.x,guardian.g.position.z,cam.position,p.pos)<.85){guardian.g.visible=guardian.shade.visible=guardian.field.visible=false}
 let fov=(immersive?64:54)+4*clamp((p.speed-3.53)/4);
 if(abs(cam.fov-fov)>.01){cam.fov=approach(cam.fov,fov,7,dt);cam.updateProjectionMatrix()}
}
function relocate(point,layer=0,yaw=player.yaw){
 if(ride){let c=ride.lift;c.height=c.floor;c.demand=null;c.open=1;ride=null}
 jumpCancel();level=layer;let p=player;p.swim=p.wet=false;p.pos.copy(point);p.yaw=p.face=yaw;p.pitch=dist(p.pos,spawn)<1?-.113:.096;p.vel.set(0,0,0);p.ground=true;p.vy=p.roll=p.speed=p.hurt=0;
 streamAt(p.pos,true);separate(p.pos,.265);trackLayer();p.base=elevation(p.pos.x,p.pos.z,p.pos.y);p.pos.y=p.base;
 current=null;guardian.active=false;releaseInput();mirrorNeeded=true;
 if(!layer)lastShadow.set(999,999,999);
 hero.g.position.copy(p.pos);hero.g.rotation.y=-p.face;animatePerson(hero,p.stride);hero.shade.position.y=p.base+.051;
 followCam(0,true);visualTick(0);
 $('veil').animate([{opacity:.91},{opacity:0}],{duration:570});checkRegion(true)
}
function returnHome(){
 let p=points.find(p=>p.type==='ember'&&p.id===save.home);
 if(!p){relocate(spawn,0,0);return}
 let dest=p.pos.clone();dest.z+=1.61;
 if(p.id==='south')dest.copy(spawn);
 relocate(dest,p.area===under?-1:0,p.id==='sky'?PI:0)
}
function revive(){
 recalc(true);clearArena(true);returnHome();player.inv=3;toast('真理余烬再次固定了你的身影');sound('fire')
}



// ---- 13-interface.js ----
let menuFrom='',wasHome=false,openPoint=null,muted=false,promptTimer=0,flashMsg=0,interactLock=false;
let visitedZone='',controlHint=0,activeDoc='',lastHUD='',lastHZ=0;
const count=o=>Object.keys(o).length,signet='<svg class="smallSeal"><use href="#seal"/></svg>';
const btn=(id,t,c='')=>'<button data-cmd="'+id+'" class="'+c+'">'+t+'</button>';
const list=(...s)=>'<div class="choices">'+s.join('')+'</div>';
const fires=()=>points.filter(p=>p.type==='ember'),pages=()=>points.filter(p=>p.type==='page');
const countTrees=()=>[1,2,3,4].filter(i=>save.pages['tree'+i]).length;
function toast(t){
 $('msg').textContent=t;clearTimeout(flashMsg);flashMsg=setTimeout(()=>$('msg').textContent='',3500)
}
function writeSave(){
 try{const s=JSON.stringify(save);localStorage.setItem(key,s);if(save.born)localStorage.setItem(slotKey(record()),s);return true}catch{
  if(!muted){toast('浏览器未开放本地存档。本次探索仍可继续。');muted=true}
  return false
 }
}
function checkRegion(force=false){
 const p=player.pos;
 let b=buildingAt(p,-.19),s=b?.site||null;
 if(!s&&level===0&&isRing(p.x,p.z))s=sites.find(t=>t.id==='E10');
 if(!s)for(let t of sites){
  if(t.r>.1&&((t.area===under)===(level<0))&&dist(p,t.pos)<t.r){s=t;break}
 }
 let extra='',key=s?.id||'',name=s?.name||'';
 if(b){
  const k=floorHere(b,p.y);
  if(ride)extra='　·　升降中　'+round(ride.lift.height)+' m';
  else if(b.kind==='spire'&&k)extra='　·　'+b.y[k]+' m';
  else extra='　·　'+shortId(b,k)
 }
 let bridge=level===0&&!s?bridgeAt(p.x,p.z):null;
 if(bridge){
  let v=bridgeH(bridge,(p.x-bridge.x)*bridge.sa+(p.z-bridge.z)*bridge.ca);
  if(p.y>v-.13&&p.y<v+2.7){
   if(!save.roads[bridge.id]){save.roads[bridge.id]=1;firstAward('cross.'+bridge.id,19,4);sound('note');writeSave()}
   key=bridge.id;name=bridge.name
  }
 }
 if(s&&!save.visited[s.id]){save.visited[s.id]=1;firstAward('land.'+s.id,17,3);writeSave()}
 if(!name)name=level<0?'B1 · 地下管廊':player.wet?'水环':hypot(p.x,p.z)<123?'学术庭园':p.x>224&&p.z< -90?'书院区':p.x< -250?p.z< -27?'西北生活区':'西南生活区':p.x>302&&p.z>23?'运动区':p.z>315&&abs(p.x)<152?'南广场':'云谷校区';
 current=s;zoneText=name;
 if(key!==visitedZone||force){
  visitedZone=key;
  const el=$('region');
  el.getAnimations().forEach(a=>a.cancel());el.textContent='';
  if(key&&!ride){
   el.textContent=name;
   el.animate([{opacity:0},{opacity:1,offset:.19},{opacity:1,offset:.61},{opacity:0}],{duration:3010,fill:'forwards'})
  }
 }
 $('place').textContent=name+extra;
 for(let u=-1;u<=1;u++)for(let v=-1;v<=1;v++)save.seen[level+'_'+(floor(p.x/20)+u)+'_'+(floor(p.z/20)+v)]=1
}
function getNearest(){
 if(ride)return null;
 const P=player.pos;let best=Infinity,a=null;
 for(let q of points){
  if((q.area===under)!==(level<0)||q.type==='page'&&save.pages[q.id]||q.type==='cache'&&record().claimed[q.id]||abs(P.y-q.pos.y)>1.78)continue;
  let d=dist(P,q.pos),size=q.type==='ember'?2.65:2.2;
  if(d>size)continue;
  let score=d-(q.type==='page'?.23:0);
  if(score<best){a=q;best=score}
 }
 let l=closestCar();
 if(l){
  const floor=l.stops.find(h=>abs(P.y-h)<.72);
  if(floor!==undefined)return {type:'lift',lift:l.id,title:floor!==l.floor||l.open<.95?'呼叫电梯':'选择楼层',pos:l.pos}
 }
 let door=nearbyDoor();
 if(door&&(!a||dist(door.pos,P)<best+.64))return {type:'door',door,title:(door.opening?'关门':'开门')+(door.tag?'　'+door.tag:''),pos:door.pos};
 return a
}
function updateUI(dt){
 let p=player;
 if(clockTime-lastHZ<.047)return;
 lastHZ=clockTime;
 checkRegion();
 nextSpot=getNearest();
 let h=nextSpot?'<kbd>E</kbd> '+({page:'拾取',cache:'拾取',talk:'交谈',echo:'倾听',lift:'',door:'',ember:save.fires[nextSpot.id]?'休息':'点亮余烬'}[nextSpot.type])+'　'+nextSpot.title:'';
 if(ride)h='◆　'+({walk:'前往电梯',board:'进入轿厢',seal:'关门',rise:ride.to>ride.at?'上行':'下行',unseal:'开门'}[ride.stage])+'　·　'+ride.lift.floorList.find(e=>e[0]===ride.to)[1];
 if(h!==lastHUD){lastHUD=h;$('action').innerHTML=h}
 combatHUD();
 const ticks=[];
 for(let i=0;i<32;i++){
  let delta=wrap(i*PI/16-p.yaw);
  if(abs(delta)>1.31)continue;
  let t=i%8===0?['北','东','南','西'][i/8]:'';
  ticks.push('<span class="'+(t?'major':'minor')+'" style="left:'+(50+delta*38.19)+'%">'+t+'</span>')
 }
 if(pin&&pin.layer===level){
  const diff=wrap(atan2(pin.x-p.pos.x,p.pos.z-pin.z)-p.yaw),d=hypot(pin.x-p.pos.x,pin.z-p.pos.z);
  ticks.push('<span style="color:#ffe996;left:'+clamp(50+diff*38.19,6,94)+'%">◆</span>');
  $('bearing').textContent=(diff<-.1?'‹ ':'')+pin.name+'　'+round(d)+' m'+(diff>.1?' ›':'')
 }else $('bearing').textContent=pin?'标记在'+(pin.layer?'地下':'地面'):'';
 $('ticks').innerHTML=ticks.join('');
 $('goals').innerHTML=controlHint>clockTime?'<kbd>W A S D</kbd> 移动　 <kbd>Shift</kbd> 短按翻滚 · 长按奔跑　 <kbd>E</kbd> 交互<br>鼠标或方向键转动视角　 <kbd>空格</kbd> 跳跃':(save.flags.treeEnd?'✦　四季已归档':('◇　四院树签　'+countTrees()+' / 4'))+'　 ·　过桥　'+count(save.roads)+' / '+bridges.length
}
function unlock(){
 releaseInput();if(document.pointerLockElement)document.exitPointerLock()
}
function requestLook(){
 if(save.freeMouse||document.pointerLockElement||phase!=='play'||document.body.classList.contains('touch'))return;
 try{$('view').requestPointerLock()?.catch(()=>{})}catch{}
}
function hideMenus(){
 $('home').hidden=true;$('menu').hidden=true;$('menu').innerHTML='';$('region').hidden=noHUD;
 $('msg').textContent='';$('hud').hidden=noHUD
}
function resume(lock=true){
 hideMenus();
 if(wasHome){wasHome=false;$('home').hidden=false;$('hud').hidden=true;phase='title';return}
 phase='play';protectSession(true);if(lock)requestLook();
 lastTick=performance.now();lastHUD='~'
}
function panel(id,kicker,title,body,cls='',back='resume'){
 if(phase==='title')wasHome=true;
 phase=id;unlock();$('hud').hidden=true;$('home').hidden=true;$('region').hidden=true;
 $('menu').hidden=false;$('menu').className=cls;
 $('menu').innerHTML='<article><header>'+signet+'<div><div class="eyebrow">'+kicker+'</div><h2>'+title+'</h2></div><button class="close" data-cmd="'+back+'" aria-label="返回">×</button></header>'+body+'<footer><span>西湖之魂　 /　 云谷</span><span>Esc　返回</span></footer></article>'
}
function pauseMenu(){
 panel('pause','T H E　L O S T　C A M P U S','行囊',
 '<div class="location">'+zoneText+'　 ·　'+climates[atTime][0]+'　 ·　'+(save.peace?'自由探索':'迎新试炼')+'</div>'+
 list(btn('resume','继续旅途','primary'),btn('bag','背包与装备　 B'),btn('lessons','一号门 · 入校试炼'),btn('portrait','查看角色　 P'),btn('map','云谷校图　 M'),btn('journal','探索手记　 J'),btn('help','操作与画面'),btn('return','回到最近的真理余烬'),btn('south','回到一号门'),btn('title','保存并返回标题'))+
 '<p class="muted">已点亮 '+count(save.fires)+' 处余烬　 ·　拾取 '+count(save.pages)+' 份记录</p>')
}
function helpMenu(){
 panel('help','C O N T R O L S　 &　 S E T T I N G S','操作与画面',
 '<div class="twocol"><div class="keylist">'+[
 ['W A S D','移动'],['鼠标 / 方向键','转动镜头'],['滚轮','拉近或拉远'],['Shift','短按翻滚，长按奔跑'],['空格 / X','跳跃 / 慢走'],['E','开关门、交谈、呼梯与乘梯'],['V','切换第一、第三人称'],['左键 / F','轻击 / 重击'],['右键','格挡，精确时机可削韧'],['鼠标中键 / R','锁定或解除 / 共振'],['Q / B','余温瓶 / 背包'],['P / L','查看角色 / 一号门教学'],['M / J','校图 / 手记'],['Tab / Esc','打开行囊或返回'],['H / T','界面 / 天色'],['F11','浏览器全屏']
 ].map(([a,b])=>'<div><span>'+a+'</span><span>'+b+'</span></div>').join('')+'</div><div>'+
 list(btn('quality','画质　'+['流畅','均衡','精细'][detail]),btn('sensitivity','鼠标灵敏度　'+['低','较低','标准','高'][save.sensitivity]),btn('capture','鼠标　'+(save.freeMouse?'自由光标':'捕获转向')),btn('day','天色　'+climates[atTime][0]),btn('audio','声音　'+(save.sound?'开':'关')),btn('confirmExit','离开确认　'+(save.confirmExit?'开':'关')),btn('peace',save.peace?'模式　自由探索':'模式　迎新试炼'))+
 '<p class="muted">'+(save.peace?'书院学长不会主动攻击。可自由进入所有已开放区域。':'一号门有三名游影，书院东门有学长的试炼。所有挑战都可绕行。')+'</p><p class="muted">自由光标模式下，按住 Alt 加左键拖动视角。捕获模式下，单击画面可以重新捕获。按 Tab 释放鼠标。长按 Shift 奔跑，避免误按 Ctrl＋W 关闭标签页。进度在本机自动保存，重返时从上次点亮的余烬出发。正常退出请先保存并返回标题。</p>'+btn('resume',wasHome?'返回标题':'继续探索','primary')+'</div></div>','wide')
}
function interact(){
 if(phase!=='play'||ride)return;const p=getNearest();if(!p){toast('靠近门、电梯、人物或发光物再按 E');return}
 openPoint=p;
 if(p.type==='page'){
  save.pages[p.id]=1;firstAward('page.'+p.id,p.category==='树签'?79:29,7);writeSave();sound('note');readPage(p)
 }else if(p.type==='cache'){
  collect(p)
 }else if(p.type==='ember'){
  save.home=p.id;save.fires[p.id]=true;clearArena(true);recalc(true);firstAward('fire.'+p.id,42,9);writeSave();
  wave(p.pos,3.1,GOLD);sound('fire');visualTick(.19);drawFrame();fireMenu()
 }else if(p.type==='door'){
  useDoor(p.door)
 }else if(p.type==='lift'){
  callCar(lifts.get(p.lift))
 }else talk(p)
}
function fireMenu(){
 let p=openPoint;
 panel('rest','E M B E R S　 O F　 T R U T H','真理余烬','<div class="location">'+p.title+'</div><p>生命、专注、精力与余温瓶已恢复。<br>等级 '+record().lvl+'　　 '+record().xp+' / '+nextPrice()+' EXP</p>'+
 list(btn('resume','起身','primary'),btn('study','升级　'+(record().xp>=nextPrice()?'◆　可提升属性':'还差 '+(nextPrice()-record().xp)+' EXP')),btn('bag','背包与装备'),...(p.id==='south'?[btn('lessons','入校试炼')]:[]),btn('travel','前往另一处余烬　('+count(save.fires)+')'),btn('day','守候天色　 /　'+climates[atTime][0]),btn('map','查看校图'),btn('journal','翻开手记')))
}
function travelMenu(){
 const unlocked=fires().filter(p=>save.fires[p.id]&&p!==openPoint);
 panel('travel','F A S T　 T R A V E L','循光而行',unlocked.length?list(...unlocked.map(p=>btn('go:'+p.id,p.title))):'<p>点亮第二处余烬后，就可以在它们之间往返。</p>'+btn('rest','返回'),'','rest')
}
function readPage(p,via='resume'){
 let hint=p.category==='树签'?'<p class="highlight">四院树签　'+countTrees()+' / 4　'+(countTrees()===4?'带给长明树下的记录者。':'')+'</p>':p.id==='prism'?'<p class="highlight">衍射回响　·　共振的范围和力度提升。</p>':'';
 panel('read','F I E L D　 N O T E　 /　 '+String(pages().findIndex(q=>q===p)+1).padStart(2,'0'),p.title,'<div class="passage">'+p.desc.replaceAll('\n','<br>')+'</div>'+hint+btn(via,via==='journal'?'返回手记':'收起　 E','primary'),'reading',via)
}
function talk(p){
 if(p.id==='welcome')return welcome();
 let desc=p.desc;
 if(p.id==='merchant'){recalc(true);desc+='\n生命和专注已恢复。'}
 if(p.id==='recorder'){
  if(save.flags.treeEnd)desc='你听见了吗？那边有人在喊你回去吃饭。';
  else if(countTrees()===4){
   desc+='\n\n你把四枚树签埋进根旁。风声忽然停了。有那么一瞬，你听见四座书院同时响起了下课铃。';
   save.flags.treeEnd=true;firstAward('end',385,128);writeSave();sound('fire')
  }
 }
 panel('talk',p.type==='echo'?'E C H O　 /　 时间回响':'Y U N G U　 /　 相遇',p.title,'<div class="passage">'+desc.replaceAll('\n','<br>')+'</div>'+btn('resume','离开　 E','primary'),'reading')
}
const replies=[
 ['新生报到','请在这里写下你的名字。你的床位还留着，钥匙……钥匙一直在你手里。'],
 ['今天是几号？','今天当然是报到日。你也听见广播了，对吧？'],
 ['图书中心怎么走？','沿水环向西。过了书院长桥，那座有三道露台的塔就在那里。升降梯在塔南。'],
 ['四座书院有什么不同？','北边是秋天和春天，南边是冬天和夏天。院中都有学生种的树。拿齐四张树签后，去西边那棵最大的树下看看。'],
 ['这里发生过什么？','……先把登记表拿稳。别让风把你也吹走了。'],
 ['门外那个人是谁？','他也是迎新的。只是现在，只认得一种打招呼的方式。你要是不想见他，就借夏之院南边的路走。']
];
function welcome(i=-1){
 let s=save.flags.enrolled?'你已经报过到了。奇怪，表格上的墨水还是湿的。':'同学，先别急。今天还有好多人没来。';
 if(i>=0){s=i===0&&save.flags.enrolled?'你的名字就在第一行。今天已经不用再写了。':replies[i][1];if(!i)save.flags.enrolled=true;writeSave()}
 panel('welcome','O R I E N T A T I O N　 /　 迎新处','迎新同学','<div class="speech">'+s+'</div>'+list(...replies.map(([q],j)=>btn('say:'+j,q)),btn('resume','告别')))
}
function journal(){
 const data=pages().filter(p=>save.pages[p.id]),n=countTrees();
 const task=save.flags.treeEnd?'四季的记忆已经回到树下。':n===4?'去 H6 与 H1 之间的长明树下，将四枚树签交给记录者。':'找到 H1 至 H4 各自庭院里的树签，再去长明树下见记录者。';
 panel('journal','F I E L D　 J O U R N A L','探索手记',
 '<div class="twocol"><section><h3>永不结束的迎新季</h3><p>'+task+'</p><p class="highlight">'+['秋','春','夏','冬'].map((s,j)=>(save.pages['tree'+(j+1)]?'◆ ':'◇ ')+s).join('　')+'</p><p class="muted">到访地标　'+count(save.visited)+' / '+sites.length+'<br>走过桥梁　'+count(save.roads)+' / '+bridges.length+'<br>已开房门　'+count(save.rooms||{})+'<br>真理余烬　'+count(save.fires)+' / '+fires().length+'<br>收集记录　'+data.length+' / '+pages().length+'</p>'+btn('map','在校图上寻路','primary')+'</section><section class="scroll"><h3>拾得的纸页</h3>'+(data.length?list(...data.map(p=>btn('read:'+p.id,p.title))):'<p class="muted">校门内有一封褪色的录取信。走近浅蓝色纸页，按 E 收入手记。</p>')+'</section></div>','wide')
}


// ---- 14-map.js ----
// The chart is generated from the same coordinate data as the 3D district.
let mapLayer=0,mapPix=null,mapView={x:0,z:0,m:1};
let placesMode=false;
const campusMarks=()=>[
 ['south',gateX,gateZ,'一号门'],['north',...plan(693,122),'北门'],['east',ENTRY.x,ENTRY.z,'书院东门'],
 ...campusGates.filter(g=>g.id!=='south'&&g.id!=='north').map(g=>[g.id,g.x,g.z,g.name]),
 ['tree',TREE.x,TREE.z,'长明树'],['E0',hallX,hallZ,'学术会堂'],['E10',0,arcR,'学术环'],['track',...plan(1197,907),'田径场']];
function allPins(){
 if(mapLayer<0)return [['root',324,-384,'根室'],['cross',0,-6,'旧水道'],...cavernDoors.map(t=>[t.id,t.p.x,t.p.z,t.id+' 地下一层'])];
 return [...campusMarks(),...buildings.map(b=>[b.id,b.gate.x,b.gate.z,b.name])]
}
function setMarker(x,z,name,layer=mapLayer){pin={x,z,name,layer};if(phase==='map')drawMap()}
function openMap(l=level){
 mapLayer=l;mapView={x:0,z:0,m:1};
 panel('map','C A M P U S　 /　 '+(l?'B1':'Y U N G U'),'云谷校区',
 '<div class="mapgrid"><div id="carto"><canvas id="chart"></canvas></div><aside><h3>'+(l===0?'地面校图':'B1 地下管廊')+'</h3><p class="muted">'+(l===0?'单击楼栋标记入口，滚轮缩放，拖动查看。':'沿铜色通道寻找楼梯和电梯。暗色支路也可以走。')+'</p><div class="chartTools">'+btn('smaller','−')+btn('centerMap','定位')+btn('bigger','＋')+'</div><select id="siteList" aria-label="选择目的地"><option value="">标记目的地…</option>'+
 allPins().map(([id,x,z,name])=>'<option value="'+id+'">'+name+'</option>').join('')+
 '</select><div class="legend"><span>▲　当前位置</span><span>✦　已点亮余烬</span><span>◇　方向标记</span></div><p class="highlight" id="pinName"></p>'+
 list(btn('switch','查看'+(l===0?'地下管廊':'地面校图')),btn('clear','移除标记'),btn('resume','返回游戏　M','primary'))+'</aside></div>','map');
 const canvas=$('chart');let pan;
 canvas.onpointerdown=e=>{canvas.setPointerCapture(e.pointerId);pan={x:e.clientX,y:e.clientY,X:mapView.x,Z:mapView.z}};
 canvas.onpointermove=e=>{
  if(!pan)return;
  const u=canvas.width/(canvas.getBoundingClientRect().width*mapPix.K);
  mapView.x=pan.X-(e.clientX-pan.x)*u;mapView.z=pan.Z-(e.clientY-pan.y)*u;drawMap()
 };
 canvas.onpointerup=e=>{
  let tap=pan&&hypot(e.clientX-pan.x,e.clientY-pan.y)<5;pan=null;
  if(!tap)return;
  const bounds=canvas.getBoundingClientRect(),px=mapView.x+(e.clientX-bounds.x-bounds.width*.5)/bounds.width*canvas.width/mapPix.K,pz=mapView.z+(e.clientY-bounds.y-bounds.height*.5)/bounds.height*canvas.height/mapPix.K;
  let chosen=null,mindist=21/sqrt(mapView.m);
  for(let p of allPins()){
   let dist=hypot(px-p[1],pz-p[2]);
   if(mapLayer===0&&estate.has(p[0])&&boundsB(estate.get(p[0]),px,pz)){chosen=p;break}
   if(dist<mindist){chosen=p;mindist=dist}
  }
  if(chosen)setMarker(chosen[1],chosen[2],chosen[3]);else setMarker(px,pz,'自定标记')
 };
 canvas.onpointercancel=()=>pan=null;
 canvas.addEventListener('wheel',e=>{
  e.preventDefault();let prev=mapView.m;
  const bounds=canvas.getBoundingClientRect(),x=(e.clientX-bounds.x)/bounds.width-.5,z=(e.clientY-bounds.y)/bounds.height-.5;
  mapView.m=clamp(prev*exp(-e.deltaY*.00154),1,6);
  mapView.x+=canvas.width/mapPix.K*x*(1-prev/mapView.m);mapView.z+=canvas.height/mapPix.K*z*(1-prev/mapView.m);
  drawMap()
 },{passive:false});
 $('siteList').onchange=e=>{
  let p=allPins().find(p=>p[0]===e.target.value);if(!p)return;
  mapView={x:p[1],z:p[2],m:2.63};setMarker(p[1],p[2],p[3])
 };
 drawMap()
}
function drawMap(){
 const cv=$('chart');if(!cv)return;
 const box=$('carto').getBoundingClientRect();
 const width=max(260,box.width-2),height=min(innerHeight*.663,width*.89);
 cv.style.height=height+'px';cv.width=width*2;cv.height=height*2;
 const g=cv.getContext('2d'),W=cv.width,H=cv.height,m=mapView.m;
 const K=min(W/1114,H/1121)*m;
 mapView.x=clamp(mapView.x,-550*(1-1/m),550*(1-1/m));mapView.z=clamp(mapView.z,-550*(1-1/m),550*(1-1/m));
 const x=v=>W*.5+(v-mapView.x)*K,z=v=>H*.5+(v-mapView.z)*K;
 mapPix={x:mapView.x,z:mapView.z,K};
 const paper=g.createRadialGradient(W*.53,H*.43,0,W*.5,H*.47,W*.77);
 paper.addColorStop(0,mapLayer?'#282224':'#28332e');paper.addColorStop(1,'#10181c');g.fillStyle=paper;g.fillRect(0,0,W,H);
 function path(points,c,w=1){
  if(!points.length)return;
  g.beginPath();g.strokeStyle=c;g.lineWidth=w;
  for(let q of points)g.lineTo(x(q.x),z(q.z));g.stroke()
 }
 function label(X,Z,text,size=23,fill='#ede0bd',plain=false){
  g.save();g.textAlign='center';g.textBaseline='middle';g.font=(plain?'':'bold ')+size+'px "Microsoft YaHei","SimSun",serif';
  g.strokeStyle='#111516dc';g.lineWidth=4.5;g.lineJoin='round';g.strokeText(text,x(X),z(Z));
  g.fillStyle=fill;g.fillText(text,x(X),z(Z));g.restore()
 }
 function slab(X,Z,w,d,a,fill,edge){
  g.save();g.translate(x(X),z(Z));g.rotate(-a);g.fillStyle=fill;g.fillRect(-w*K/2,-d*K/2,w*K,d*K);
  if(edge){g.strokeStyle=edge;g.lineWidth=1.32;g.strokeRect(-w*K/2,-d*K/2,w*K,d*K)}
  g.restore()
 }
 g.lineCap='round';g.lineJoin='round';
 for(let i=-12;i<=12;i++){
  path([xz(-1200,i*100),xz(1200,i*100)],'#ab9b7323',1);
  path([xz(i*100,-1200),xz(i*100,1200)],'#ab9b7323',1)
 }
 for(let id in save.seen){
  let [l,i,j]=id.split('_').map(Number);if(l===mapLayer)slab(i*20+10,j*20+10,20,20,0,'#d7a85310')
 }
 if(!mapLayer){
  for(let segment of boundaryLines)path(segment,'#b69e73',max(1.6,K*1.15));
  for(let p of waterways)for(let j=1;j<p.length;j+=2)path([p[j-1],p[j],p[j+1]||p[j]],'#375a61',p[j].y*K*2);
  for(let p of paths)if(p.area===surface)path([p.a,p.b],'#85755763',K*p.w);
  for(let q of bridges)slab(q.x,q.z,q.w*2,q.d*2,q.a,save.roads[q.id]?'#e5c28a':'#94907a','#211f1a');
  for(let p of drawings){
   let color={lab:'#88705d',college:'#586867',flat:'#605947',food:'#894e38',crossing:'#897053',villa:'#6f5f47',track:'#6e473a'}[p.type]||'#675952';
   if(p.type==='oval'){
    g.save();g.beginPath();g.ellipse(x(p.x),z(p.z),p.w*K/2,p.d*K/2,-p.a,0,TAU);g.fillStyle=color;g.fill();g.strokeStyle='#d5b579';g.stroke();g.restore();continue
   }
   slab(p.x,p.z,p.w,p.d,p.a,color,save.visited[p.id]?'#efcf85':'#ad9578')
  }
  const arc=[];
  for(let j=0;j<=90;j++){let a=mix(arcStart,arcEnd,j/90);arc.push(xz(arcR*sin(a),arcR*cos(a)))}
  g.lineCap='butt';path(arc,'#c7a87f',30.4*K);path(arc,'#6e6050',27*K);
  g.beginPath();g.arc(x(hallX),z(hallZ),44*K,0,TAU);g.fillStyle='#87775f';g.fill();g.lineWidth=1.82;g.strokeStyle='#e0c28e';g.stroke();
  for(let b of buildings){
   if((b.id.length>3||b.kind==='villa'||b.id==='ET')&&m<1.91)continue;
   let tag=b.kind==='college'?b.id+' '+['秋','春','夏','冬'][b.index]:b.id;
   let key=b.kind==='food'||b.kind==='college'||['E12','H6','J1'].includes(b.id);
   if(m>2.03&&b.kind!=='flat'&&b.kind!=='villa')tag=b.name;
   label(b.x,b.z,tag,key?24:clamp(16*m,17,23),key?'#ffe69e':'#e3d5b8');
   if(m>1.84)label(b.gate.x,b.gate.z,'△',17,'#9beddd')
  }
  for(let [id,u,v,t] of campusMarks())label(u,v,id==='E0'&&m<1.68?'E0':t,id==='tree'?27:23,id==='tree'?'#ffd36f':'#f4dfb4');
  if(m>1.46)for(let q of bridges)label(q.x,q.z,q.name,19,'#a1d1de',true)
 }else{
  for(let p of tunnelPaths){
   path(p,'#a58c6770',max(7,6.4*K));path(p,'#e0bf846e',max(2,4.61*K))
  }
  for(let {b} of cavernDoors){
   slab(b.x,b.z,b.w,b.d,b.a,'#604b3b','#e8bc77');label(b.x,b.z,b.id,23)
  }
  label(324,-384,'根室',24,'#ffe3a4');label(0,-6,'旧水道',24,'#ffe3a4')
 }
 for(let p of fires())if(save.fires[p.id]&&mapLayer===(p.area===under?-1:0))label(p.pos.x,p.pos.z,'✦',33,'#ffcd5e');
 if(pin&&pin.layer===mapLayer)label(pin.x,pin.z,'◇',46,'#ffffb1');
 if(level===mapLayer){
  g.save();g.translate(x(player.pos.x),z(player.pos.z));g.rotate(player.yaw);g.beginPath();
  g.moveTo(0,-20);g.lineTo(12,12);g.lineTo(0,8);g.lineTo(-12,12);g.closePath();
  g.fillStyle='#fffbc7';g.shadowColor='#000';g.shadowBlur=8;g.fill();g.restore()
 }
 g.fillStyle='#e9d2a0';g.font='21px Georgia';g.textAlign='center';g.fillText('N',W-51,39);
 g.beginPath();g.moveTo(W-51,46);g.lineTo(W-40,89);g.lineTo(W-51,78);g.lineTo(W-62,89);g.fill();
 const scale=m>2.6?25:100;
 g.fillRect(23,H-36,K*scale,2);g.fillText(scale+' m',23+K*scale*.5,H-48);
 $('pinName').textContent=pin?pin.name+' · '+round(dist(player.pos,pin))+' m':''
}


// ---- 15-aim.js ----
// A tap commits on release. Holding either Shift only changes gait. Time
// stamps keep a tap a tap even when a shader stalls the next animation frame.
const gripShift={since:-1,held:false},holdDelay=185;
function shiftPress(e){
 if(gripShift.since>=0)return;
 gripShift.since=e.timeStamp;gripShift.held=false
}
function runningShift(){
 if(gripShift.since<0||!(keys.has('ShiftLeft')||keys.has('ShiftRight')))return false;
 if(performance.now()-gripShift.since>=holdDelay)gripShift.held=true;
 return gripShift.held
}
function shiftRelease(e){
 if(keys.has('ShiftLeft')||keys.has('ShiftRight')||gripShift.since<0)return;
 const elapsed=e.timeStamp-gripShift.since;
 gripShift.since=-1;gripShift.held=false;
 if(phase==='play'&&elapsed>=0&&elapsed<holdDelay&&!e.altKey&&!e.ctrlKey&&!e.metaKey)dodge()
}
// Samples picked up while a pointer is being re-centred by the browser
// must not become a turn. Keep no inertia, even over tab or menu changes.
const sight={until:0,last:0,credit:0,hOffset:0,occluded:0,lastAngle:0,manual:-Infinity};
function resetSight(){
 const n=performance.now();
 sight.until=n+68;sight.last=n;sight.credit=70;drag=null
}
function releaseInput(){
 keys.clear();gripShift.since=-1;gripShift.held=false;resetSight();
 liftGuard();duel.queueFor=0;duel.queue='';touchX=touchZ=0;touchRun=false;
 if(typeof touchContact!=='undefined')touchContact.move=touchContact.look=-1;
 if($('pad'))$('pad').firstElementChild.style.transform='none'
}
function turnView(yaw,pitch){
 if(yaw===0&&pitch===0)return;
 sight.manual=clockTime;
 if(ride)ride.manualLook=true;
 if(duel.focus){
  sight.hOffset=clamp(sight.hOffset+yaw,-.96,.96);
  player.yaw=wrap(sight.lastAngle+sight.hOffset)
 }else player.yaw=wrap(player.yaw+yaw);
 player.pitch=clamp(player.pitch+pitch,-1.19,1.18)
}
function look(dx,dy,source='touch',now=performance.now()){
 const length=hypot(dx,dy);
 if(!Number.isFinite(length)||!length||phase!=='play'||document.hidden)return false;
 if(source==='lock'){
  if(now<sight.until)return false;
  const d=now-sight.last;sight.last=now;
  // Discard a lone warp after a pause and extreme single reports. Limit
  // total motion by elapsed real time to tolerate high polling-rate mice.
  if(length>190||(d>145&&length>61))return false;
  sight.credit=min(168,sight.credit+max(d,0)*5.15);
  const scale=min(1,sight.credit/length);
  sight.credit=max(0,sight.credit-length);dx*=scale;dy*=scale
 }else if(length>480)return false;
 const scale=source==='touch'?1:[.57,.78,1,1.26][save.sensitivity]||1;
 turnView(dx*.00258*scale,dy*.00226*scale);return true
}
function trackFoe(dt){
 const e=duel.focus,p=player;
 if(!e)return;
 const t=e.g.position,d=dist(p.pos,t);
 if(!e.active||e.hp<=0||d>21.4||abs(p.pos.y-t.y)>2.75){duel.focus=null;return}
 sight.occluded=blockedPath(p.pos,t)?sight.occluded+dt:0;
 if(sight.occluded>.27){duel.focus=null;return}
 // A target crossing the centre of the capsule has an undefined bearing.
 // Freeze below the dead radius and rate-limit any turn when it emerges.
 if(d>.54){
  const error=wrap(faceFoe(e)-sight.lastAngle);
  const limit=dt*mix(1.8,4.55,clamp((d-.54)/1.35));
  sight.lastAngle=wrap(sight.lastAngle+clamp(error*(1-exp(-14*dt)),-limit,limit))
 }
 p.yaw=wrap(sight.lastAngle+sight.hOffset);
 if(!p.roll&&!duel.attack)p.face=sight.lastAngle
}


// ---- 15-controls.js ----
function cycleDay(){
 save.time=(atTime+1)%climates.length;setTime(save.time);writeSave();drawFrame();
 if(phase==='play')toast('云谷　 /　'+climates[atTime][0]);
 else if(phase==='rest')fireMenu();else helpMenu()
}
function command(str){
 const [k,v]=str.split(':');
 studioCmd(k,v);growthCmd(k,v);
 if(k==='start'){if(!save.born)studioOpen('identity');else{wasHome=false;controlHint=clockTime+12;startGame()}}
 if(k==='trail')trailMenu();
 if(k==='startAt')beginAt(v);
 if(k==='resume')resume();
 if(k==='centerMap'){mapView={x:player.pos.x,z:player.pos.z,m:2.81};drawMap()}
 if(k==='smaller'||k==='bigger'){mapView.m=clamp(mapView.m*(k==='bigger'?1.5:1/1.5),1,6);drawMap()}
 if(k==='help')helpMenu();
 if(k==='map')openMap();
 if(k==='switch')openMap(mapLayer?0:-1);
 if(k==='clear'){pin=null;drawMap()}
 if(k==='journal')journal();
 if(k==='rest')fireMenu();
 if(k==='travel')travelMenu();
 if(k==='read')readPage(points.find(p=>p.type==='page'&&p.id===v),'journal');
 if(k==='say')welcome(+v);
 if(k==='quality'){detail=(detail+1)%3;save.quality=detail;resize();drawFrame();writeSave();helpMenu()}
 if(k==='sensitivity'){save.sensitivity=(save.sensitivity+1)%4;writeSave();helpMenu()}
 if(k==='confirmExit'){save.confirmExit=!save.confirmExit;protectSession(!wasHome);writeSave();helpMenu()}
 if(k==='capture'){save.freeMouse=!save.freeMouse;writeSave();helpMenu()}
 if(k==='audio'){
  save.sound=!save.sound;writeSave();initSound();if(bus)bus.gain.setTargetAtTime(save.sound?.48:0,audio.currentTime,.08);
  sound('note');helpMenu()
 }
 if(k==='day')cycleDay();
 if(k==='peace'){save.peace=!save.peace;clearArena(false);writeSave();helpMenu()}
 if(k==='return'||k==='go'||k==='south'){
  if(k==='go')save.home=v;
  recalc(true);clearArena(true);
  if(k==='south')relocate(spawn,0,0);else returnHome();
  writeSave();resume();sound('fire')
 }
 if(k==='deck'){changeDeck(openPoint.lift,+v);resume();sound('lift')}
 if(k==='title'){
  writeSave();protectSession(false);keys.clear();noHUD=wasHome=false;clearArena(false);
  relocate(spawn);hideMenus();titleCamera();hero.g.visible=hero.shade.visible=false;
  $('region').hidden=$('hud').hidden=true;$('home').hidden=false;phase='title';labelStart()
 }
}
function labelStart(){$('begin').textContent=save.born?'继续探索　·　'+origins[record().role][0]:'选择出身';$('slotsBtn').hidden=!save.born}
function setupUI(){
 labelStart();controlsTouch();
 document.addEventListener('click',e=>{const b=e.target.closest('button[data-cmd]');if(b)command(b.dataset.cmd)});
 window.addEventListener('keydown',e=>{
  if(['Space','ArrowUp','ArrowDown','ArrowLeft','ArrowRight','Tab'].includes(e.code)&&(phase==='play'||e.code==='Tab'))e.preventDefault();
  if(e.repeat||gpuWaiting)return;
  const c=e.code;
  if(phase==='title'){if(c==='Enter'||c==='Space')command('start');return}
  if(phase==='loading')return;
  if(phase!=='play'){
   if(inStudio()){
    if(phase==='portrait'&&c==='Space'){e.preventDefault();mirrorCmd('performHold');return}
    if(['Escape','Tab','KeyP','KeyB'].includes(c))leaveStudio();
    else if(c==='Enter'&&phase==='identity')command('choose');
    else if(c==='Enter'&&phase==='outfit')command('wear');
    else if(e.target.id!=='studyTime'&&(c==='ArrowRight'||c==='ArrowLeft'))fitting.yaw+=c==='ArrowRight'?.31:-.31;
    return
   }
   if(c==='Escape'||c==='Tab'){
    const back=document.querySelector('#menu button.close')?.dataset.cmd;
    if(back&&back!=='resume'){command(back);return}
   }
   if(c==='Escape'||c==='Tab'||(c==='KeyM'&&phase==='map')||(c==='KeyJ'&&phase==='journal')||(c==='KeyE'&&['rest','read','talk','lift'].includes(phase)))resume(c!=='Escape');
   return
  }
  if(c==='ControlLeft'||c==='ControlRight'){
   if(!keys.has('ControlLeft')&&!keys.has('ControlRight'))toast('长按 Shift 奔跑，Ctrl＋W 会关闭网页');
   return
  }
  if(e.ctrlKey||e.metaKey)return;
  keys.add(c);
  if(c==='KeyE')interact();
  if(c==='KeyM')openMap();
  if(c==='KeyJ')journal();
  if(c==='Escape'||c==='Tab')pauseMenu();
  if(c==='Space')actionJump();
  if(c==='ShiftLeft'||c==='ShiftRight'){if(!e.ctrlKey&&!e.altKey&&!e.metaKey)shiftPress(e)}
  if(c==='KeyF')strike(true);
  if(c==='KeyR')resonance();
  if(c==='KeyQ')castSip();
  if(c==='KeyL')lessonMenu();
  if(c==='KeyB')studioOpen('outfit');
  if(c==='KeyP')studioOpen('portrait');
  if(c==='KeyT')cycleDay();
  if(c==='KeyV'){firstPerson=!firstPerson;followCam(0,true);toast(firstPerson?'第一人称视角':'第三人称视角')}
  if(c==='KeyH'){noHUD=!noHUD;$('hud').hidden=$('region').hidden=noHUD}
 });
 window.addEventListener('keyup',e=>{
  keys.delete(e.code);if(e.code==='ShiftLeft'||e.code==='ShiftRight')shiftRelease(e)
 });
 const canvas=$('view');
 canvas.addEventListener('contextmenu',e=>e.preventDefault());
 canvas.addEventListener('auxclick',e=>{if(e.button===1)e.preventDefault()});
 canvas.addEventListener('mousedown',e=>{
  if(phase!=='play')return;
  if(e.sourceCapabilities?.firesTouchEvents)return;
  e.preventDefault();
  if(e.button===1){aimFoe();return}
  if(e.button===0&&e.altKey){if(!document.pointerLockElement)drag={x:e.clientX,y:e.clientY};return}
  if(e.button===0){strike();if(document.pointerLockElement!==canvas)requestLook()}
  if(e.button===2)watchGuard()
 });
 document.addEventListener('pointerlockchange',()=>{
  const on=document.pointerLockElement===canvas,wasLocked=mouseLock;
  mouseLock=on;resetSight();
  if(on&&(phase!=='play'||save.freeMouse||document.hidden)){document.exitPointerLock();return}
  if(!on&&wasLocked&&phase==='play')pauseMenu()
 });
 document.addEventListener('pointerlockerror',()=>{if(phase==='play')toast('按住 Alt 加左键拖动或用方向键转动视角')});
 window.addEventListener('mouseup',e=>{if(e.button===2)liftGuard();if(e.button===0)drag=null});
 canvas.addEventListener('mouseleave',()=>{if(!document.pointerLockElement)drag=null});
 window.addEventListener('mousemove',e=>{
  if(phase!=='play')return;
  if(e.sourceCapabilities?.firesTouchEvents)return;
  if(document.pointerLockElement===canvas&&mouseLock)look(e.movementX,e.movementY,'lock');
  else if(drag){
   if(!(e.buttons&1)||!e.altKey){drag=null;return}
   look(e.clientX-drag.x,e.clientY-drag.y,'drag');drag.x=e.clientX;drag.y=e.clientY
  }
 });
 canvas.addEventListener('wheel',e=>{if(phase==='play')player.zoom=clamp(player.zoom+e.deltaY*.003,1.73,7.3)},{passive:true});
 function dropControls(){if(phase==='play')writeSave();releaseInput();if(typeof fitting!=='undefined')fitting.drag=null;if(phase==='play')pauseMenu()}
 window.addEventListener('blur',dropControls);
 window.addEventListener('focus',resetSight);
 document.addEventListener('visibilitychange',()=>{if(document.hidden){dropControls();writeSave()}else resetSight()});
 window.addEventListener('pagehide',writeSave)
}
let audio,bus,wind,windFilter,noiseBuffer,nextChime=0,nextChord=0;
function initSound(){
 if(!save.sound)return;
 if(audio){audio.resume().catch(()=>{});return}
 try{
  audio=new AudioContext();bus=audio.createGain();bus.gain.value=.48;bus.connect(audio.destination);
  noiseBuffer=audio.createBuffer(1,audio.sampleRate*4,audio.sampleRate);
  const raw=noiseBuffer.getChannelData(0),r=rng(461);
  for(let j=0;j<raw.length;j++)raw[j]=r()*2-1;
  let source=audio.createBufferSource();source.buffer=noiseBuffer;source.loop=true;
  windFilter=audio.createBiquadFilter();windFilter.type='lowpass';windFilter.frequency.value=620;
  wind=audio.createGain();wind.gain.value=.093;source.connect(windFilter).connect(wind).connect(bus);source.start()
 }catch{audio=null;bus=null}
}
function chime(freq,volume,decay=1,delay=0,kind='sine',end=0,fade=.033){
 if(!audio||!bus||!save.sound)return;
 let t=audio.currentTime+delay,o=audio.createOscillator(),g=audio.createGain();o.type=kind;
 o.frequency.setValueAtTime(freq,t);if(end)o.frequency.exponentialRampToValueAtTime(end,t+decay);
 g.gain.setValueAtTime(.0001,t);g.gain.linearRampToValueAtTime(volume,t+fade);g.gain.exponentialRampToValueAtTime(.0001,t+decay);
 o.connect(g).connect(bus);o.start(t);o.stop(t+decay+.02)
}
function rustle(vol,freq,duration){
 if(!audio||!save.sound)return;
 const t=audio.currentTime,s=audio.createBufferSource(),f=audio.createBiquadFilter(),g=audio.createGain();s.buffer=noiseBuffer;
 f.type='bandpass';f.frequency.value=freq;f.Q.value=.72;
 g.gain.setValueAtTime(vol,t);g.gain.exponentialRampToValueAtTime(.0001,t+duration);
 s.connect(f).connect(g).connect(bus);s.start(t,rd(0,1.7));s.stop(t+duration)
}
function sound(key){
 if(!audio||!save.sound)return;
 if(key==='step'){rustle(.24,level<0?1120:640,.15);chime(level<0?137:100,.154,.119,0,'sine',48,.008)}
 if(key==='doors'){rustle(.24,674,.29);chime(206,.071,.49,.031,'triangle',68);chime(93,.08,.31,.37,'sine',55)}
 if(key==='motor'){chime(53,.183,1.51,0,'sine',79);rustle(.186,143,1.39)}
 if(key==='splash'){rustle(.36,1897,.69);rustle(.11,834,.71)}
 if(key==='land'){rustle(.26,311,.29);chime(79,.17,.32,0,'sine',32)}
 if(key==='note'||key==='lift')for(let i=0;i<3;i++)chime([523,658,784][i],.099,1.4,i*.102);
 if(key==='fire')for(let i=0;i<5;i++)chime([196,294,392,587.33,880][i],.123,3.1,i*.13);
 if(key==='roll'||key==='cast'){rustle(.248,481,.45);chime(162,.16,.48,0,'sine',key==='roll'?54:610)}
 if(key==='warn')chime(83,.24,1.32,0,'triangle',220,.84);
 if(key==='boom'){rustle(.66,450,.66);chime(124,.46,.67,0,'sine',24)}
}
function updateSound(dt){
 if(!audio||!save.sound||!wind)return;
 let water=level===0&&waterField(player.pos.x,player.pos.z)<12,f=level<0?226:water?980:410;
 windFilter.frequency.setTargetAtTime(f+66*sin(clockTime*.75),audio.currentTime,.21);
 wind.gain.setTargetAtTime(water?.13:.086,audio.currentTime,.4);
 if(clockTime>nextChord){
  let base=level<0?65.41:current?.kind==='college'?98:atTime===2?73.42:87.31;
  chime(base,.059,12,0,'sine',base,1.7);chime(base*1.501,.052,10,1.2,'sine',base*1.499,1.8);
  nextChord=clockTime+8.5
 }
 if(clockTime>nextChime){
  const n=pick([0,3,5,7,10,12,14]),hz=(level<0?98:196)*2**(n/12);
  if(level<0){rustle(.094,840,.64);chime(640,.052,.78,.1,'sine',490)}
  else{chime(hz,.052,4,0,'sine',0,.068);chime(hz*2.004,.016,2.5,.016)}
  nextChime=clockTime+rd(2.1,5.9)
 }
}


// ---- 15-session.js ----
// Keep the browser in charge of reserved keys. Only an active journey
// has transient state (position, combat and uncommitted discoveries).
function leaveWarning(e){
 writeSave();releaseInput();
 if(phase==='play')pauseMenu();
 e.preventDefault();e.returnValue=true
}
function protectSession(playing){
 window.removeEventListener('beforeunload',leaveWarning);
 if(playing&&save.confirmExit)window.addEventListener('beforeunload',leaveWarning)
}
let gpuWaiting=false;
function watchGraphics(){
 const canvas=$('view');
 canvas.addEventListener('webglcontextlost',e=>{
  e.preventDefault();if(gpuWaiting)return;
  gpuWaiting=true;
  const saved=writeSave();releaseInput();unlock();
  if(phase==='play')pauseMenu();
  $('gfxStatus').textContent=(saved?'已在本机保存进度。':'暂时无法写入本机存档。')+'正在等待显卡恢复。若画面长时间没有恢复，可用流畅画质重新载入。';
  $('gfxPause').hidden=false
 });
 $('gfxReload').onclick=()=>{
  if(!gpuWaiting)return;
  save.quality=0;
  if(!writeSave()&&!window.confirm('存档写入失败，重新载入可能会丢失进度。仍要继续吗？'))return;
  protectSession(false);location.reload()
 };
 canvas.addEventListener('webglcontextrestored',()=>{
  if(!gpuWaiting)return;
  // WebGLRenderer restores programs and textures. The contents of all
  // shadow/reflection targets, however, have to be drawn from scratch.
  setTime(atTime);lastTick=performance.now();resetSight();
  if(window.loadedYungu){
   if(inStudio())drawStudio();else drawFrame()
  }
  gpuWaiting=false;$('gfxPause').hidden=true;
  if(window.loadedYungu)toast('画面已恢复，按 Tab 或选择继续旅途')
 })
}


// ---- 16-combat.js ----
// Real-time actions run on the same substeps as movement. The roll animation,
// the player's immunity, hit recovery and perfect guard are separate clocks.
const duel={attack:null,guard:false,guardFor:0,relax:0,reset:0,lag:0,cast:0,sip:0,heals:3,chain:0,link:0,spark:0,focus:null,queue:'',queueFor:0};
const enemies=[],trails=[];
let battleText='',battleUntil=0,earnedText='',earnedUntil=0;
function gained(x,g){
 earnedText='+'+x+' EXP'+(g?'　·　遗识 +'+g:'');earnedUntil=clockTime+2.7
}
function learn(id){
 const v=record().lesson;
 if(v[id])return;
 v[id]=1;
 if(id==='parry'||id==='evade'||id==='break')firstAward('lesson.'+id,14,4);
 writeSave()
}
function battleLine(msg,t=1.35){battleText=msg;battleUntil=clockTime+t}
function liftGuard(){
 if(duel.guard){duel.reset=max(duel.reset,.18);duel.relax=.118*clamp(duel.guardFor/.073)}
 duel.guard=false;duel.guardFor=0
}
function jumpCancel(){
 liftGuard();Object.assign(duel,{reset:0,relax:0,attack:null,lag:0,cast:0,sip:0,chain:0,link:0,spark:0,queue:'',queueFor:0,focus:null});
 player.charge=player.inv=player.roll=player.hurt=0;
 for(let o of trails){effects.remove(o.g);o.mat.dispose()}
 trails.length=0;battleText=''
}
function canAct(){
 return phase==='play'&&!ride&&!player.swim&&player.hp>0&&!player.roll&&!player.hurt&&!duel.sip&&!player.charge
}
function watchGuard(){
 const p=player;
 if(!canAct()||duel.attack||duel.guard||p.stamina<3)return;
 duel.guard=true;duel.guardFor=duel.reset>0?vitals.perfect:0;
 p.face=duel.focus?sight.lastAngle:p.yaw;
 if(duel.reset<=0)chime(330,.061,.19,0,'triangle',260,.012);
 learn('guard')
}
function castSip(){
 const p=player;
 if(!canAct()||duel.attack||!p.ground)return;
 if(!duel.heals){battleLine('空瓶　·　在余烬休息以补充');return}
 if(p.hp>=vitals.hp){battleLine('生命已满');return}
 liftGuard();duel.sip=.97;duel.heals--;sound('note')
}
function closestFoe(maxRange=13,byLook=false){
 let choice=null,best=Infinity;
 for(let e of enemies){
  if(!e.active||e.hp<=0)continue;
  const q=e.g.position,d=player.pos.distanceTo(q);
  if(d>maxRange||abs(player.pos.y-q.y)>2.65||blockedPath(player.pos,q))continue;
  const delta=abs(wrap(atan2(q.x-player.pos.x,player.pos.z-q.z)-player.yaw));
  if(byLook&&delta>1.24)continue;
  const score=d+delta*(byLook?2.71:.71);
  if(score<best){choice=e;best=score}
 }
 return choice
}
function aimFoe(){
 if(duel.focus){duel.focus=null;return}
 duel.focus=closestFoe(19.5,true);
 sight.lastAngle=player.yaw;sight.hOffset=sight.occluded=0;
 if(!duel.focus)battleLine('接近一名游影后可锁定')
}
function faceFoe(e){return atan2(e.g.position.x-player.pos.x,player.pos.z-e.g.position.z)}
function strike(heavy=false){
 const p=player;
 if(!canAct())return;
 if(duel.attack){
  if(duel.attack.length-duel.attack.age<.245){duel.queue=heavy?'heavy':'light';duel.queueFor=.26}
  return
 }
 const w=record().gear[0],a=arms[w],cost=round(a[5]*(heavy?1.77:1));
 if(p.stamina<cost){battleLine('精力不足');return}
 liftGuard();
 let target=duel.focus||closestFoe(a[heavy?3:2]+1.77,true);
 p.face=target?faceFoe(target):p.yaw;
 p.stamina-=cost;
 const len=heavy?a[4]*1.24+.254:a[4];
 duel.chain=!heavy&&duel.link>0?(duel.chain+1)%3:0;duel.link=len+.54;
 duel.lag=len*.85+.13;
 duel.attack={heavy,w,age:0,length:len,impact:len*(heavy?.56:.41),hit:false,face:p.face,flip:duel.chain===1?-1:1,
  range:a[heavy?3:2],power:heavy?vitals.heavy:round(vitals.light*(duel.chain===2?1.19:1)),
  stagger:round(vitals.stagger*(heavy?2.22:1)),glow:a[8]};
 rustle(.213,heavy?254:730,len*.86);
 learn(heavy?'heavy':'light')
}
function arcLight(a){
 const g=joint(effects,player.pos.x,player.pos.y+(a.heavy?.932:1.12),player.pos.z);
 g.rotation.order='YXZ';g.rotation.set(a.heavy?-.139:.082,-a.face,(a.heavy?.48:.233)*a.flip);
 const mat=new T.MeshBasicMaterial({color:a.glow,transparent:true,opacity:.83,blending:T.AdditiveBlending,side:T.DoubleSide,depthWrite:false});
 const n=42,all=a.heavy&&[2,6].includes(a.w);
 const geo=G('swipe'+(all?'0':'1'),()=>{
  const p=[],ix=[];
  for(let i=0;i<=n;i++){
   const t=i/n,ang=(t-.5)*(all?TAU:2.75),w=sin(t*PI);
   for(let j=0;j<2;j++){
    const r=1-j*.166*w*w;
    p.push(sin(ang)*r,0,-cos(ang)*r);
    if(i&&j){const q=i*2;ix.push(q-2,q-1,q,q,q-1,q+1)}
   }
  }
  const geo=new T.BufferGeometry();geo.setAttribute('position',new T.Float32BufferAttribute(p,3));geo.setIndex(ix);return geo
 });
 g.add(new T.Mesh(geo,mat));trails.push({g,mat,r:a.range,life:a.heavy?.321:.202,t:0})
}
function blockedPath(A,B){
 for(let t=.18;t<.93;t+=.15){
  let x=mix(A.x,B.x,t),z=mix(A.z,B.z,t),y=mix(A.y,B.y,t)+1.02;
  for(let b of around(x,z))if(b.closed!==false&&b.area!==under&&b.hi>y&&b.lo<y&&includes(b,x,z,.081))return true
 }
 return false
}
function resolveStrike(a){
 a.hit=true;arcLight(a);
 const wide=a.heavy&&[2,6].includes(a.w);
 if(wide)wave(player.pos,a.range,a.glow,.35);
 for(let e of enemies){
  if(!e.active||e.hp<=0)continue;
  let q=e.g.position,d=player.pos.distanceTo(q);
  if(d>a.range+e.radius||abs(player.pos.y-q.y)>2.51||blockedPath(player.pos,q))continue;
  if(!wide&&abs(wrap(faceFoe(e)-a.face))>(a.heavy?1.287:1.011)+(d<1.2?.52:0))continue;
  hurtFoe(e,a.power,a.stagger,a.glow)
 }
}
function resonance(){
 const p=player;
 if(!canAct()||duel.attack||p.fp<17)return;
 liftGuard();p.fp-=17;p.charge=.68;
 let r=save.pages.prism?7.9:5.7;
 sound('cast');wave(p.pos,r,0x9ff9ea,.43);
 for(let e of enemies)if(e.active&&p.pos.distanceTo(e.g.position)<r&&!blockedPath(e.g.position,p.pos)){
  hurtFoe(e,round(record().stats[5]*1.2+(save.pages.prism?14:7)),13,0x9ff9ea)
 }
}
function fighting(dt){
 const s=duel,p=player;
 for(let t of ['reset','relax','lag','link','spark','queueFor'])s[t]=max(0,s[t]-dt);
 trackFoe(dt);
 if(s.guard){s.guardFor+=dt;p.face=approachAngle(p.face,s.focus?sight.lastAngle:p.yaw,26,dt)}
 if(s.sip>0){
  s.sip=max(0,s.sip-dt);
  if(s.sip<=0){p.hp=min(p.hp+.53*vitals.hp,vitals.hp);wave(p.pos,1.09,0xffca6d);battleLine('余温瓶　·　生命回复')}
 }
 const a=s.attack;
 if(a){
  a.age+=dt;
  if(!a.hit&&a.age>=a.impact)resolveStrike(a);
  if(a.age>=a.length){
   s.attack=null;
   if(s.queueFor>0&&s.queue){let h=s.queue==='heavy';s.queue='';s.queueFor=0;strike(h)}
  }
 }
 for(let j=trails.length-1;j>=0;j--){
  const t=trails[j],f=(t.t+=dt)/t.life;
  if(f>=1){effects.remove(t.g);t.mat.dispose();trails.splice(j,1);continue}
  t.g.scale.setScalar(t.r*mix(.44,1,smooth(f)));
  t.mat.opacity=sin(PI*pow(f,.65))*.47
 }
}
// The shoulders, torso and wrist carry the action. The equipped model stays
// parented to the hand during the entire animation.
function guardWeight(a){
 if(a.study)return a.study.pressure*(a.study.guard?1:0);
 const s=duel;
 return a===hero&&phase==='play'&&(s.guard||s.relax>0&&!player.roll&&!s.attack&&!player.charge&&!s.sip)
  ? smooth(max(s.guard?s.guardFor/.073:0,s.relax/.118)) : 0
}
function actionPose(a){
 a.guardPose=0;a.cutPose=null;
 if(a!==hero||phase!=='play'&&!a.study)return;
 const s=a.study||duel,{arm,elbow}=a.limbs[1],other=a.limbs[0],prop=a.prop;
 if(s.guard||s.relax>0&&!player.roll&&!s.attack&&!player.charge&&!s.sip){
  const u=guardWeight(a);
  const shift=(node,x,y,z)=>node.quaternion.slerp(new T.Quaternion().setFromEuler(new T.Euler(x,y,z)),u);
  a.guardPose=u;a.chest.rotation.x-=.163*u;a.chest.rotation.y=mix(a.chest.rotation.y,.261,u);
  a.head.rotation.y-=.177*u;a.head.rotation.x+=.148*u;
  shift(arm,.889,.01,.251);shift(elbow,1.251,-.08,-.316);
  shift(other.arm,.944,-.044,-.231);shift(other.elbow,1.628,.02,.482);
  shift(prop,-2.17,.61,.575)
 }else if(s.sip){
  let f=sin(s.sip/.97*PI);
  other.arm.rotation.x+=.74*f;other.arm.rotation.z+=.31*f;
  other.elbow.rotation.x+=1.89*f;a.head.rotation.x+=.31*f
 }else if(s.attack){
  let q=s.attack,t=clamp(q.age/q.length),wide=q.heavy;
  const rise=smooth(t/(wide?.37:.22)),release=smooth((t-(wide?.35:.19))/(wide?.36:.4)),weight=rise*(1-smooth((t-.65)/.35)),arc=(1-2*release)*q.flip;
  a.cutPose={wide,arc,weight,release};
  a.chest.rotation.y+=weight*arc*(wide?1.12:.89);
  a.chest.rotation.x-=weight*(wide?.3:.124)*release;
  arm.rotation.x=mix(arm.rotation.x,wide?2.618-1.798*release:1.352,weight);
  arm.rotation.z=mix(arm.rotation.z,.32-arc*.28,weight);
  elbow.rotation.x=mix(elbow.rotation.x,.48-.43*release,weight);
  prop.rotation.x=mix(prop.rotation.x,wide?-2.04-.74*release:-3.02,weight);
  prop.rotation.z+=weight*arc*.99;
  other.arm.rotation.x+=weight*(wide?.75:-.76);
  other.elbow.rotation.x+=weight*.59;a.head.rotation.y-=weight*arc*.53
 }
}
function hurtFoe(e,from,stagger,glow,parry=false){
 if(e.hp<=0)return;
 const broken=e.stun>0,power=round(from*(broken?1.52+.012*record().stats[6]:1));
 e.hp=max(0,e.hp-power);e.hit=.201;e.quiet=0;
 e.poise=broken?0:max(0,e.poise-stagger);
 chime(parry?1381:238,.141,.42,0,'triangle',parry?1139:69,.009);rustle(.29,952,.211);
 const g=e.g.position;
 if(!e.hp){
  e.wind=e.stun=0;e.active=false;e.fade=.63;e.warning.visible=false;
  e.field.visible=false;
  const r=record();r.defeats[e.id]=(r.defeats[e.id]||0)+1;
  if(duel.focus===e)duel.focus=null;
  wave(g,e===guardian?7:2.1,0xffd273);
  if(e===guardian){
   save.flags.guardian=1;if(!r.arms.includes(6))r.arms.push(6);
   sound('fire');toast('书院学长退让　·　获得回声环与共振刻印')
  }else learn('down');
  giveXP(e.reward,e.chips,true);
  battleLine(e.name+'　·　消散',1.7);return
 }
 if(!e.poise&&!broken){
  e.stun=e===guardian?2.14:1.88;e.wind=0;e.cd=.84;
  e.warning.visible=false;e.field.visible=false;learn('break');wave(g,1.66,0xffeba7,.26);
  battleLine((parry?'完美格挡　·　':'')+'失衡　趁机反击',e.stun)
 }else if(parry)battleLine('完美格挡　·　削韧 '+stagger);
 else battleLine((broken?'失衡追击　':'命中　')+power,.72);
 if(e!==guardian&&!broken&&e.wind>.32&&stagger>=26)e.wind=min(e.prepare,e.wind+.18);
 wave(g,.68,glow,.196)
}
function incoming(e){
 const p=player;
 if(p.inv>0){
  if(p.roll>0){learn('evade');battleLine('掠影　·　闪避成功')}
  return 'immune'
 }
 const block=duel.guard&&abs(wrap(faceFoe(e)-p.face))<1.68;
 if(block&&duel.guardFor<vitals.perfect){
  duel.guardFor=vitals.perfect;duel.spark=.38;
  const pressure=42+round(record().stats[3]*.78);
  p.stamina=min(vitals.stamina,p.stamina+6);
  shake=.046;learn('parry');wave(p.pos,1.794,0xffdda2,.33);hurtFoe(e,0,pressure,0xffde83,true);return 'perfect'
 }
 let damage=e.power,drain=round(damage*.91+8),stun=.314;
 if(block&&p.stamina>=drain){
  p.stamina-=drain;damage*=.156;stun=0;duel.lag=.31;learn('block');
  battleLine('格挡　·　精力 −'+drain);wave(p.pos,.94,0xb6eaf7,.26)
 }else{
  if(block){p.stamina=0;stun=.88;duel.lag=.67;battleLine('破防　·　精力耗尽')}
  liftGuard();duel.attack=null;duel.sip=duel.queueFor=0;p.charge=0
 }
 let net=max(1,round(damage*(1-vitals.guard)));
 p.hp=max(0,p.hp-net);p.inv=stun?.59:.118;injury=stun?.47:.117;p.hurt=stun;shake=stun?.125:.031;
 if(!block)battleLine('受击　−'+net);
 if(p.hp<=0)revive();
 return stun?(block?'broken':'hurt'):'guard'
}


// ---- 16-hud.js ----
let touchX=0,touchZ=0,touchRun=false;
const touchContact={move:-1,look:-1};
function controlsTouch(){
 const pad=$('pad'),canvas=$('view'),finger=touchContact,coarse=matchMedia('(pointer:coarse)').matches;
 function touchMode(){document.body.classList.add('touch')}
 if(coarse)touchMode();
 function direction(e){
  let r=pad.getBoundingClientRect(),dx=e.clientX-r.left-r.width*.5,dy=e.clientY-r.top-r.height*.5,dr=hypot(dx,dy),q=min(dr,r.width*.36);
  touchRun=dr>r.width*.355;
  touchX=dr>5?dx/dr:0;touchZ=dr>5?-dy/dr:0;
  pad.firstElementChild.style.transform='translate('+q*touchX+'px,'+(-q*touchZ)+'px)'
 }
 pad.onpointerdown=e=>{pad.setPointerCapture(e.pointerId);finger.move=e.pointerId;direction(e)};
 pad.onpointermove=e=>{if(e.pointerId===finger.move)direction(e)};
 pad.onlostpointercapture=pad.onpointerup=pad.onpointercancel=()=>{touchX=touchZ=0;touchRun=false;finger.move=-1;pad.firstElementChild.style.transform='none'};
 canvas.addEventListener('pointerdown',e=>{
  if(e.pointerType!=='touch'||phase!=='play')return;
  touchMode();e.preventDefault();finger.look=e.pointerId;finger.x=e.clientX;finger.y=e.clientY;canvas.setPointerCapture(e.pointerId)
 });
 canvas.addEventListener('pointermove',e=>{
  if(phase!=='play'||finger.look!==e.pointerId)return;
  look((e.clientX-finger.x)*2.51,(e.clientY-finger.y)*2.21);finger.x=e.clientX;finger.y=e.clientY
 });
 canvas.onlostpointercapture=canvas.onpointerup=canvas.onpointercancel=e=>{if(finger.look===e.pointerId)finger.look=-1};
 for(let b of document.querySelectorAll('[data-pad]')){
  const id=b.dataset.pad;
  b.onpointerdown=e=>{
   if(phase!=='play')return;
   e.preventDefault();b.setPointerCapture(e.pointerId);
   ({jump:actionJump,roll:dodge,lock:aimFoe,sip:castSip,echo:resonance,light:()=>strike(),heavy:()=>strike(true),guard:watchGuard,use:interact,menu:pauseMenu,map:()=>openMap(),bag:()=>command('bag')})[id]()
  };
  b.onlostpointercapture=b.onpointerup=b.onpointercancel=()=>{if(id==='guard')liftGuard()}
 }
}
function guideStep(){
 const q=record().lesson,p=player.pos;
 if(save.peace||level<0||dist(p,spawn)>51.4)return '';
 const touch=document.body.classList.contains('touch');
 const step=(key,ex,tag)=>'<span>一号门　 /　 入校试炼</span><br><kbd>'+(touch?tag:key)+'</kbd>　'+ex;
 if(!q.move)return step('W A S D','向校门前进，右前方可点亮余烬','左摇杆');
 if(!save.fires.south&&!enemies.some(t=>t.active)&&!q.down)return step('E','在金光旁休息，蓝光处可拾取期刊','交互');
 if(!q.light)return step('左键','轻击　·　靠近左侧引路人即可练习','轻');
 if(!q.roll)return step('Shift','短按翻滚　·　长按奔跑','闪');
 if(!q.heavy)return step('F','重击　·　打空敌人的金色架势条','重');
 if(!q.guard)return step('右键','面向游影，按住格挡','守');
 if(!q.parry)return step('右键','光环收拢时按下，完美格挡可削韧','守');
 if(!q.down)return step('左键','对失衡的游影追击','轻');
 if(!q.study)return step('E','去余烬消耗 EXP，选择升级的属性','交互');
 return ''
}
function combatHUD(){
 const p=player,r=record(),a=duel.focus||closestFoe(18);
 for(let [id,k] of [['hp','hp'],['fp','fp'],['sp','stamina']])$(id).style.width=clamp(p[k]/vitals[k]*100,0,100)+'%';
 $('fight').hidden=!a;
 if(a){
  $('foeName').textContent=(duel.focus?'◇　':'')+a.name;
  $('bossLife').style.width=clamp(a.hp/a.life*100,0,100)+'%';
  $('bossBalance').style.width=clamp(a.poise/a.stance*100,0,100)+'%';
  $('warning').textContent=a.stun>0?'失衡　·　追击伤害提升':a.wind>0?'蓄势　'+(a.wind<.33?'◆　格挡':'◇　留意光环'):duel.guard?'正在防守':'中键　锁定　 /　 短按 Shift　翻滚'
 }
 let mark=$('reticle');mark.hidden=!duel.focus;
 if(duel.focus){
  const q=duel.focus.g.position.clone();q.y+=1.21*duel.focus.size;
  cam.updateMatrixWorld();q.project(cam);
  mark.hidden=q.z>1;mark.style.left=(.5+.5*q.x)*100+'%';mark.style.top=(.5-.5*q.y)*100+'%'
 }
 const st='等级 '+r.lvl+'　 '+r.xp+' / '+nextPrice()+' EXP　 ·　 余温瓶 '+duel.heals;
 if($('statsHud').textContent!==st)$('statsHud').textContent=st;
 $('feed').textContent=battleUntil>clockTime?battleText:'';
 $('earned').textContent=earnedUntil>clockTime?earnedText:'';
 if(!r.lesson.move&&player.travel>2.6)learn('move');
 const m=guideStep();if($('practice').dataset.last!==m){$('practice').innerHTML=m;$('practice').dataset.last=m}
}
function studyMenu(msg=''){
 if(!openPoint||openPoint.type!=='ember'||player.pos.distanceTo(openPoint.pos)>3.48)return;
 let r=record(),price=nextPrice(),can=r.xp>=price;
 let stats=r.stats.map((v,i)=>'<button class="attribute" data-cmd="improve:'+i+'"'+(v>=99||!can?' disabled':'')+'><span>'+statsCN[i]+'</span><small>'+statText[i]+'</small><b>'+v+(v>=99?' MAX':'　›　'+(v+1))+'</b></button>').join('');
 panel('study','E M B E R S　 /　 成 长','余烬升级',
  '<div class="bio"><div>等级　'+r.lvl+'</div><span>'+r.xp+' EXP</span></div>'+
  '<p class="note">'+(msg?msg+'　·　':'')+(can?'选择一项属性，消耗 '+price+' EXP 立即提升一级。':'升级需要 '+price+' EXP，还差 '+(price-r.xp)+' EXP。探索与战斗均可获得。')+'</p>'+
  '<div class="levels">'+stats+'</div><div class="metrics battle">'+['生命','专注','精力','遗识'].map((n,i)=>'<div>'+n+' <b>'+[vitals.hp,vitals.fp,vitals.stamina,r.echo][i]+'</b></div>').join('')+'</div>'+btn('rest','返回余烬','primary'),'growth','rest')
}
function collect(p){
 unlockItem(p.id);visualTick(0);
 const journal=p.id[0]==='j',i=+p.id[1];
 let text=journal?journals[i][2]:arms[i][0]+'与'+wardrobe[i].join('、')+'已收入背包。可以跨出身自由搭配。';
 panel('found',journal?'J O U R N A L　 /　 期刊':'R E L I C S　 /　 行装',journal?journals[i][0]:p.title,
  '<p class="highlight">'+(journal?journals[i][1]:origins[i][0]+'的遗物')+'</p><p>'+text+'</p>'+list(btn('quick:'+p.id,journal?'装备这本期刊':'穿戴全套并更换武器','primary'),btn('bag','查看背包'),btn('resume','先收起来')),'reading')
}
function lessonMenu(){
 const r=record(),q=r.lesson;
 const touchGuide=document.body.classList.contains('touch')?'<p class="note">左摇杆移动，推到底奔跑。右侧空白处滑动转向。锁为锁定，饮为回复，鸣为共振。轻、重、守、闪分别对应轻击、重击、格挡和翻滚。</p>':'';
 panel('lessons','I　 /　 O R I E N T A T I O N','一号门 · 入校试炼',
  touchGuide+'<div class="twocol"><section><h3>操作</h3>'+[
   ['move','W A S D　移动，鼠标转向'],['light','左键　轻击，连续挥击至三段'],['heavy','F　重击，消耗更多精力削韧'],
   ['roll','Shift　长按奔跑，短按翻滚，前 '+round(vitals.inv*1000)+' 毫秒无敌'],['evade','让来袭的光环穿过翻滚的身影'],['guard','右键　面朝游影，按住格挡'],
   ['parry','在命中前 '+round(vitals.perfect*1000)+' 毫秒内开始格挡'],['break','击空金色架势条，令对手失衡'],
   ['down','击败一名游影'],['study','在真理余烬升级一次']
   ].map(([k,t])=>'<div class="task'+(q[k]?' done':'')+'">'+(q[k]?'◆':'◇')+'　'+t+'</div>').join('')+
  '</section><section><h3>门前的三道回声</h3><p class="note">校门外左侧的引路人出手最慢。靠近后按鼠标中键锁定。等悬在胸口的光环收紧，按下右键。持久格挡消耗精力，精力不足会破防。</p>'+
  '<p class="note">故事中的三名游影会在余烬休息后重现。背包里的期刊可以用于延长翻滚与完美格挡的判定。普通死亡保留经验值。</p>'+
  list(btn('practice','在一号门开始练习','primary'),btn('resume','继续旅途'))+'</section></div>','wide')
}
function growthCmd(k,v){
 if(k==='study')studyMenu();
 if(k==='improve'&&levelUp(+v)){learn('study');studyMenu(statsCN[+v]+'提升至 '+record().stats[+v])}
 if(k==='quick'&&record().claimed[v]){
  if(v[0]==='j')equip(5,+v[1]);else for(let j=0;j<5;j++)equip(j,+v[1]);
  resume();toast('已装备　'+(v[0]==='j'?journals[+v[1]][0]:origins[+v[1]][4]+'套装'))
 }
 if(k==='lessons')lessonMenu();
 if(k==='practice'){
  save.peace=false;save.born=true;writeSave();clearArena(true);recalc(true);wasHome=false;relocate(spawn,0,0);resume()
 }
}


// ---- 16-progression.js ----
// The first seven numbers in the archive are level-independent attributes.
const statsCN=['生命','集中力','耐力','力量','敏捷','智识','感应'];
const statText=['提高生命上限','提高专注上限与恢复','提高精力与恢复','强化近身重击与架势伤害','提高轻击和移动攻击伤害','强化仪器、重击与共振','提升遗识收益与破韧回报'];
const origins=[
 ['本科生','你似乎记得，有人在书院等你。',11,[12,11,12,11,12,12,10],'四季誓约',0x6c2e38,0xc29461,0x383a44,0xb08bbb,'均衡 · 近身'],
 ['博士生','笔记的最后一页，还有一场没做完的实验。',12,[12,14,12,8,9,16,10],'暮白观测',0xb5aaa1,0x86999e,0x354451,0x98d8d5,'智识 · 结晶'],
 ['教职工','你曾教人辨认真理。如今讲台上只剩空白。',13,[11,16,10,8,9,19,9],'深绛星仪',0x632c3e,0xb69657,0x25262e,0xe8bf70,'集中 · 术式'],
 ['工作人员','钟声停下以后，你是最后一个巡楼的人。',10,[16,8,15,16,9,8,7],'守夜工坊',0x614331,0xb3844e,0x354047,0xff9c46,'力量 · 守势'],
 ['游客','本来只想来看看。走着走着，就找不到出口了。',10,[10,10,10,8,16,9,16],'雾林远行',0x63614b,0xa59766,0x494f49,0x97c985,'敏捷 · 游走'],
 ['迷失者','没有姓名、档案与归属。门却为你开着。',1,[10,10,10,10,10,10,10],'漂泊灰布',0x695c57,0x998673,0x493d3b,0xcf8b7c,'初始等级一 · 自由成长']
];
const equipSlots=['武器','头盔','上衣','裤子','鞋子','期刊'];
const wardrobe=[
 ['星纹半盔','院徽轻甲','绣铭护腿','叠金甲靴'],
 ['刻度镜架','结晶实验长衣','仪器束带裤','雾白护靴'],
 ['月相冠','典仪长袍','讲席长裤','鎏金长靴'],
 ['煤铜护帽','熔痕围甲','铆钉护膝裤','炉灰工靴'],
 ['旅行软帽','驮囊短衣','登山束脚裤','鹿皮短靴'],
 ['残纱兜帽','旧绷带与灰衣','缝补长裤','裹足布']
];
// Damage and timing belong to fictional in-game actions only.
const arms=[
 ['四季直剑',21,1.95,2.66,.43,13,15,3,0xecd188,'院徽在刃上缺了一角。连续轻击容易打断游影。'],
 ['折光探针',18,2.29,3.48,.38,11,11,5,0x82d6e4,'载片映出两道月光。重击时放出一束折光。'],
 ['星历法杖',19,2.61,5.2,.62,16,18,5,0xf5be6f,'尚未登记的星座。在重击时震动周围的空气。'],
 ['余火重锤',31,2.12,2.98,.73,20,32,3,0xfa9149,'旧工坊的钟声。重击极易打破游影的架势。'],
 ['雨迹伞剑',17,2.14,3.02,.33,9,11,4,0x9fd5bc,'雾中人的伞。起手迅速，精力消耗较少。'],
 ['无名枯枝',16,1.88,2.59,.47,10,19,3,0xc69772,'长明树掉落的第一枝。笨拙，仍在发芽。'],
 ['回声环',24,2.24,4.12,.48,14,26,5,0xc1afff,'书院学长的回声。重击震开周围的游影。']
];
const journals=[
 ['Physical Review Letters','时间的折页','翻滚无敌时间延长 0.10 秒，完美格挡窗口延长 0.08 秒。'],
 ['Scientific Reports','观察笔记','战斗获得的经验值提高 20%。'],
 ['PLOS ONE','脉搏','最大生命提高 15%。'],
 ['Materials Letters','淬火边界','受到的伤害降低 12%。'],
 ['Nature Communications','交谈的余响','每次击败游影恢复 18 点生命和 12 点专注。'],
 ['Advanced Materials','残晶','轻击与重击造成的架势伤害提高 25%。']
];
const dropNames=['H1 秋之院','E4 理学楼','E13 教学中心','F17 西北食堂','C17 云谷食堂','H5 书院食堂'];
const outfitDefense=[.158,.094,.109,.257,.075,.044],portion=[0,.15,.45,.23,.17];
function birth(role=0,sex=0){
 const x=origins[role];
 return {role,sex,lvl:x[2],stats:[...x[3]],xp:0,echo:0,sets:[role],arms:[role],titles:[],gear:[role,-1,role,role,role,-1],claimed:{},lesson:{},defeats:{},visits:{},crafted:false}
}
const record=()=>save.rpg;
// Save v2 is shared by the single-file and hosted builds. Repair damaged
// fields individually so an incomplete loadout cannot prevent returning home.
function restoreRecord(d){
 const table=x=>x&&typeof x==='object'&&!Array.isArray(x)?x:{};
 const integer=(x,fallback,lo=0,hi=Number.MAX_SAFE_INTEGER)=>Number.isSafeInteger(x)&&x>=lo&&x<=hi?x:fallback;
 const value={...newGame(),...d};
 for(let k of ['flags','fires','pages','visited','roads','seen','rooms'])value[k]=table(value[k]);
 value.quality=integer(value.quality,1,0,2);value.time=integer(value.time,0,0,2);
 value.sensitivity=integer(value.sensitivity,2,0,3);value.freeMouse=value.freeMouse===true;value.confirmExit=value.confirmExit!==false;
 value.home=typeof value.home==='string'?value.home:'';
 for(let k of ['born','peace','sound'])if(typeof value[k]!=='boolean')value[k]=k!=='peace';
 const src=table(value.rpg),role=integer(src.role,0,0,origins.length-1),sex=integer(src.sex,0,0,1);
 const defaults=birth(role,sex),r=value.rpg={...defaults,...src,role,sex};
 for(let k of ['claimed','lesson','defeats','visits'])r[k]=table(r[k]);
 r.lvl=integer(r.lvl,defaults.lvl,1,999);r.xp=integer(r.xp,0);r.echo=integer(r.echo,0);
 r.stats=defaults.stats.map((v,i)=>integer(r.stats?.[i],v,1,99));
 for(let [k,n] of [['sets',wardrobe.length],['arms',arms.length],['titles',journals.length]]){
  const found=Array.isArray(r[k])?r[k].filter(i=>Number.isInteger(i)&&i>=0&&i<n):[];
  if(k!=='titles')found.push(role);
  for(let i=0;i<n;i++)if(r.claimed[(k==='titles'?'j':'s')+i])found.push(i);
  if(k==='arms'&&value.flags.guardian)found.push(6);
  r[k]=[...new Set(found)]
 }
 r.gear=defaults.gear.map((v,j)=>owned(j,r.gear?.[j],r)?r.gear[j]:v);
 return value
}
function ensureProgress(){save=restoreRecord(save)}
function nextPrice(lvl=record().lvl){return 44+4*lvl+floor(lvl*lvl*.046)}
function numbers(r=record()){
 const [v,m,t,f,a,k,s]=r.stats,w=arms[r.gear[0]],book=r.gear[5];
 const hp=round((58+4*v)*(book===2?1.15:1)),fp=34+6*m,stamina=53+4*t;
 let guard=0;
 for(let j=1;j<5;j++)guard+=(outfitDefense[r.gear[j]]||0)*portion[j];
 if(book===3)guard+=.12;
 const light=round(w[1]*(.61+r.stats[w[7]]*.023+a*.014));
 const heavy=round(light*(1.58+.026*f+.014*k));
 const stagger=round((w[6]+f*.47)*(book===5?1.25:1));
 return {hp,fp,stamina,guard,light,heavy,stagger,inv:book===0?.39:.29,perfect:book===0?.266:.186,focus:6+m*.41,breath:14+t*.86,gold:1+.022*s}
}
let vitals;
function recalc(refill=false){
 vitals=numbers();
 for(let k of ['hp','fp','stamina'])player[k]=refill?vitals[k]:min(vitals[k],player[k])
}
function giveXP(xp,shards=0,fight=false){
 const r=record(),p=round(xp*(fight&&r.gear[5]===1?1.2:1)),gold=round(shards*vitals.gold);
 r.xp+=p;r.echo+=gold;
 if(fight&&r.gear[5]===4){player.hp=min(vitals.hp,player.hp+18);player.fp=min(vitals.fp,player.fp+12)}
 if(typeof gained==='function')gained(p,gold);writeSave();return p
}
function firstAward(id,xp,coins=0){
 const r=record();if(r.visits[id])return false;
 r.visits[id]=1;giveXP(xp,coins);return true
}
function unlockItem(code){
 const r=record(),i=Number(code.slice(1));if(r.claimed[code])return;
 if(code[0]==='s'&&origins[i]){
  if(!r.sets.includes(i))r.sets.push(i);
  if(!r.arms.includes(i))r.arms.push(i)
 }else if(code[0]==='j'&&journals[i]){
  if(!r.titles.includes(i))r.titles.push(i)
 }else return;
 r.claimed[code]=true;giveXP(32,12);sound('note')
}
function owned(j,i,r=record()){
 if(i===-1)return j>0;
 return (j===0?r.arms:j===5?r.titles:r.sets).includes(i)
}
function equip(j,i){
 if(!Number.isInteger(j)||j<0||j>=6||!owned(j,i))return false;
 let r=record();r.gear[j]=i;recalc();dress(hero,r);
 sound('note');writeSave();return true
}
function itemText(j,i){return i<0?'未装备':j===0?arms[i][0]:j===5?journals[i][0]:wardrobe[i][j-1]}
function levelUp(i){
 const a=record(),cost=nextPrice();
 if(phase!=='study'||!openPoint||openPoint.type!=='ember'||player.pos.distanceTo(openPoint.pos)>3.48||!Number.isInteger(i)||i<0||i>6||a.stats[i]>=99||a.xp<cost)return false;
 a.xp-=cost;a.stats[i]++;a.lvl++;
 recalc(true);writeSave();sound('fire');return true
}
// Each identity has its own inventory and exploration state on this browser.
function slotKey(r){return key+'.slot.'+r.role+'.'+r.sex}
function readSlot(role,sex){
 try{
  const data=JSON.parse(localStorage.getItem(slotKey({role,sex})));
  if(data?.version===2&&data.rpg?.role===role&&data.rpg.sex===sex)return restoreRecord(data)
 }catch{}
 return null
}
function takeIdentity(role,sex){
 if(save.born)writeSave();
 const preferences={confirmExit:save.confirmExit,sensitivity:save.sensitivity,freeMouse:save.freeMouse,quality:save.quality,time:save.time,sound:save.sound};
 const existing=readSlot(role,sex);
 save={...newGame(),...(existing||{rpg:birth(role,sex)}),...preferences,born:true};
 ensureProgress();recalc(true);dress(hero,record());resetAllDoors();
 for(let slot of [...liveFloors.values()])removeSpace(slot);
 clearArena(true);jumpCancel();firstPerson=noHUD=false;wasHome=false;startGame();
 controlHint=clockTime+9.4;writeSave()
}


// ---- 16-ruins.js ----
// Hand-placed breaches with procedural filament geometry.
// Sweep rings have asymmetric radial fluting, so the silhouette survives grazing light.
const sweepBatches=new Map(),deferredRuins=[];
const darkBark=0x453731,oldBark=0x655243,coal=0x2e2930,wax=0xde8d4b;
function braid(points,width,color=darkBark,kind='bark',endRadius=.02,slender=false){
 const path=new T.CatmullRomCurve3(points.map(a=>xyz(...a)));
 const len=path.getLength();
 const n=clamp(round(len*(slender?1.45:2.2)),8,width>5?145:90),k=slender?5:width>6?32:width>1.89?19:width>.32?13:8;
 // Unwrap along the sap flow. A complete number of tiles meets at the seam.
 const circumference=max(1,round(TAU*width*.825));
 const frames=path.computeFrenetFrames(n,false),seed=rd(0,TAU);
 const p=path.points[0],key=[floor(p.x/66),floor(p.z/66),color,kind,target.id].join('/');
 let b=sweepBatches.get(key);if(!b){b={verts:[],inds:[],uv:[],seams:[],kind:kind==='bark'?41:kind,color,group:target};sweepBatches.set(key,b)}
 b.width=max(width,b.width||0);
 const start=b.verts.length/3;
 for(let i=0;i<=n;i++){
  const u=i/n,c=path.getPointAt(u),f=frames.normals[i],q=frames.binormals[i];
  const taper=pow(1-u,.71)*(1-endRadius)+endRadius;
  if((kind==='bark'||kind===27)&&width*taper>.143)
   obstructLens(c,width*taper*1.079);
  const base=b.verts.length/3;b.seams.push(base,base+k);
  for(let j=0;j<=k;j++){
   let a=TAU*(j%k)/k+.21*sin(u*7+seed)+u*.77;
   let radius=width*taper*(.91+.12*sin(a*4.13+seed+u*3.1)+.053*sin(21*u+a*2)+.074*cos(a*6.3+seed));
   let x=cos(a)*radius,y=sin(a)*radius;
   b.verts.push(c.x+f.x*x+q.x*y,c.y+f.y*x+q.y*y,c.z+f.z*x+q.z*y);
   b.uv.push(circumference*j/k+seed,u*len+.934*seed);
   if(i&&j<k){
    let a0=start+(i-1)*(k+1)+j;
    b.inds.push(a0,a0+1,a0+k+2,a0+k+2,a0+k+1,a0)
   }
  }
 }
 if(kind===27){
  const indices=b.far??(b.far=[]),sides=max(5,round(k*.427)),stride=3;
  for(let i=0;i<n;i+=stride){
   const row=start+i*(k+1),next=start+min(n,i+stride)*(k+1);
   for(let j=0;j<sides;j++){
    const a=round(k*j/sides),b=round(k*(j+1)/sides);
    indices.push(row+a,row+b,next+b,next+b,next+a,row+a)
   }
  }
 }
}
function sweepDone(){
 for(let b of sweepBatches.values()){
  const g=polygonGeo(b.verts,b.inds,b.uv),n=g.attributes.normal;
  for(let j=0;b.seams&&j<b.seams.length;j+=2){
   const a=b.seams[j],c=b.seams[j+1];
   const v=V(n.getX(a)+n.getX(c),n.getY(a)+n.getY(c),n.getZ(a)+n.getZ(c)).normalize();
   n.setXYZ(a,v.x,v.y,v.z);n.setXYZ(c,v.x,v.y,v.z)
  }
  if(b.far?.length){
   const n=b.inds.length;
   g.setIndex(b.inds.concat(b.far));g.userData.crownIndices=n;g.setDrawRange(0,n)
  }
  g.computeBoundingSphere();solid(g,b.color,b.kind,b.group).userData.rootWidth=b.width
 }
 sweepBatches.clear()
}
function snare(pts,r,c=darkBark,vein=false,amount=5){
 braid(pts,r,c,'bark',.058);
 const path=new T.CatmullRomCurve3(pts.map(a=>V(...a)));
 const steps=clamp(round(path.getLength()*1.28),10,50);
 const frame=path.computeFrenetFrames(steps,false);
 for(let k=0;k<amount;k++){
  const tw=rd(-2.72,2.72),scale=rd(.095,.29)*r;
  let p=[],decay=rd(.68,1);
  for(let j=0;j<=steps;j++){
   const f=j/steps,d=r*(1-f*.89),a=k*TAU/amount+f*tw+sin(j*.63)*.19,off=d*rd(.84,1.21);
   let v=path.getPointAt(f).addScaledVector(frame.normals[j],off*sin(a)).addScaledVector(frame.binormals[j],off*cos(a));
   p.push(v.toArray());if(f>decay)break
  }
  braid(p,scale,choose(.55)?oldBark:coal,'bark',.08,true);
  if(vein&&k%3===0){
   const l=2+floor(rd(1,steps*.4)),q=p.slice(l,l+floor(rd(4,10)));
   if(q.length>2)braid(q,.015+r*.017,0xffab49,'lit',.39,true)
  }
 }
}
function dangling(x,y,z,len,color=darkBark){
 const s=rd(.18,.66);
 const a=[[x,y,z],[x+s,y-len*.28,z+.23],[x+s*.39,y-len*.66,z+.58],[x+s*.14,y-len,z+.86]];
 braid(a,rd(.023,.079),color,'bark',.015,true);
 near(72,()=>{if(choose(.6))for(let i=0;i<8;i++){
  let t=rd(.08,.73);
  oval(x+s*sin(t*4.1),y-len*t,z+.83*t,.054,.173,.114,choose(.3)?0x937442:0x51603a,'moss',rd(0,TAU),.57,.36,0)
 }})
}
function fallingGarden(x,y,z,len,h,c){
 for(let j=0;j<len*2.25;j++){
  const X=x+rd(-.5,.5)*len,t=rd(.09,h);
  dangling(X,y,z,t);if(choose(.6)){
   let v=rd(.48,1.51);
   crown(X,y-.19,z+.026,v,v*.59,tint(c,rd(.74,1.26)));
   if(t>1.91)crown(X+.19,y-t*.45,z+.42,v*.41,t*.34,tint(c,rd(.77,1.08)))
  }
 }
}
function fissure(x,z,a,L,w=.098,burn=false,base=.064){
 const n=ceilN(L/.53),side=x=>x<.45?.2+x:.88-.68*x;
 let p=[x,base,z],dir=a,step=L/n;
 for(let j=0;j<n;j++){
  const f=j/n;
  dir=a+rd(-.72,.72);
  let q=[p[0]+sin(dir)*step,base,p[2]+cos(dir)*step];
  let width=w*side(f)*rd(.58,1.5);
  line(p,q,width,.027,0x1d1a1c,'raw');
  if(burn&&j%6!==1){
   line([p[0],base+.017,p[2]],[q[0],base+.017,q[2]],width*.23,.012,choose(.72)?0xff843d:0xcc562b,'lit')
  }
  if(choose(.27)){
   const m=dir+.78*pick([-1,1]),l=rd(.23,1.14);
   line(p,[p[0]+l*sin(m),base,p[2]+l*cos(m)],width*.43,.018,0x2d2825,'raw')
  }
  p=q
 }
}
const ceilN=Math.ceil;
function scatterField(x,z,rx,rz,n,palette=0,y=.07){
 const color=palette===1?[0xf0ae50,0x7e5734,0x754531,0xb9702b]:palette===2?[0x7c8861,0x788e43,0x365e42,0xb5aa72]:palette===3?[0x4c2924,0xc83820,0x83412b,0x99502c]:palette===4?[0x9bb5cb,0x46687e,0xbac2b9,0x978f7d]:[0xad956d,0x82644e,0x563832,0x85562b];
 near(65,()=>{
  for(let i=0;i<n;i++){
   const a=rd(0,TAU),d=sqrt(rd()),X=x+rx*d*sin(a),Z=z+rz*d*cos(a),r=rd(.041,.134);
   if(i%11===1){oval(X,y,Z,.97*r,.61*r,.78*r,0x483f36,'stone',a,rd(0,.94),0,0);continue}
   if(i%17===0){
    box(X,y+.018,Z,r*.73,.024,r*2,0x8aafb1,'glass',a,rd(-.27,.33));
    continue
   }
   oval(X,y+.016,Z,r,.014,r*.48,pick(color),'cloth',rd(0,TAU),rd(-.29,.31),rd(-.15,.15),0)
  }
 })
}
function upheaval(x,z,a,d,size=1){
 frame(x,z,a,()=>{
  near(123,()=>{
   for(let j=0;j<d;j++){
    let sign=pick([-1,1]),r=rd(.22,1.16)*size,sz=rd(-.54,.54),X=rd(-1.7,1.7),Z=rd(-.53,.53)*d;
    if(abs(X)<.45)r*=1.46;
    box(X,.049+r*.113,Z,r,.16*r,r*rd(.71,1.65),pick([0x5c584f,0x837b70,0x797065]),'stone',rd(-.28,.28),rd(-.32,.32),-.37*sign);
    for(let k=0;k<6;k++)rock(X+rd(-.67,.67),Z+rd(-.53,.53),r*rd(.09,.44),.036);
    if(choose(.61))tuft(X+.62*sign,Z,rd(.44,1.44),pick([0x7e7d4b,0x728547,0xa09369]))
   }
   fissure(0,-d*.62,0,d*1.6,.21,true,.079)
  })
 })
}
function tornBanner(x,y,z,w,h,c,glyph){
 const v=[],ix=[],n=16,m=18;
 for(let j=0;j<=n;j++)for(let k=0;k<=m;k++){
  let u=k/m-.5,t=j/n,i=j*(m+1)+k;
  let end=t**7*(rd(.01,.24)+.34*abs(u)+.043*sin(k*2));
  v.push(...xyz(x+w*(u+.21*t*t),y-h*(t-end),z+.1*sin(u*14+t*2)+.44*t*t).toArray());
  if(j&&k&&!(j>8&&choose(.04)))ix.push(i-m-2,i-1,i,i-m-2,i,i-m-1)
 }
 solid(polygonGeo(v,ix),c,'cloth');
 if(glyph)sign(x,y-h*.36,z+.21,w*.81,h*.24,glyph,'',0,'#cba873','',false)
}
function husk(x,z,r){
 near(75,()=>{
  for(let j=0;j<6;j++){
   const a=j*TAU/6;
   oval(x+r*.28*sin(a),.3*r,z+r*.28*cos(a),.216*r,.63*r,.23*r,0x98664d,'bark',a,.43,0,1)
  }
  oval(x,r*.47,z,r*.31,r*.41,r*.31,0xf8c77b,'lit')
 })
}


// ---- 16-spirits.js ----
// Three sentries occupy separate recesses on the two sides of the arrival
// court. The central approach to the ember remains clear.
function usher(i){
 const a=person([4,2,1][i]),h=joint(a.head),g=joint(a.chest),light=[0xffb952,0x78cee1,0xff7960][i],pale=[0xb28c55,0x578090,0xaa5742][i];
 const c=[0x453339,0x28363c,0x44262b][i],gold=0xb68954,dark=0x282329;
 const coat=profile([[-.69,.258,.217],[-.52,.218,.18],[-.21,.219,.163],[.035,.176,.149],[.238,.206,.166],[.447,.26,.189],[.51,.231,.16],[.576,.133,.117]]);
 part(g,coat,0,0,.011,1,1,1,c,QUILT);
 for(let j=0;j<23;j++){
  const theta=TAU*j/23,sz=.4+.23*cos(j*5.33);
  const fn=(u,t)=>{
   let angle=theta+u*.31+.24*t,rad=.179+.112*pow(t,2);
   return [sin(angle)*(rad+.028),.067-(.73+sz*.327)*t-.061*sin(u*PI)*pow(t,6),cos(angle)*rad+.059*t]
  };
  loft(g,fn,tint(c,.84+.41*sz),QUILT,4,9);
  if(j%3===0)fillet(g,t=>fn(.2,t),.0037,pale,PLATE,11,4)
 }
 for(let j=0;j<6;j++)wrapPart(g,0,.114+j*.056,-.027,.201+.009*j,.106,.162+.006*j,j%2?dark:0x624c3c,PLATE,1.16,.016);
 shape(h,0,.022,.002,.141,.184,.147,dark,HIDE,0,0,0,3);
 for(let s of [-1,1]){
  const f=(u,v)=>{
   let y=.178-.309*v-.058*v*v*(1-u),r=.131*pow(max(.05,sin(.19+v*2.61)),.39);
   return [s*(.003+r*sin(u*1.63)),y,-.027-r*cos(u*1.63)-.057*(1-u)**3+.008*sin(v*3.4)]
  };
  loft(h,f,pale,PLATE,17,16);
  for(let t of [0,.19,.96])fillet(h,v=>f(t,v),.0048,t>.1?gold:light,t>.1?PLATE:'lit',18);
  shape(h,s*.063,.013,-.171,.059,.011,.009,light,'lit',.03,-s*.43,s*.21,1);
  for(let j=0;j<4+i;j++){
   const x=s*(.083+j*.043);
   strip(h,[s*(.049+j*.025),.106,.018],[x,.231+.073*cos(j+i)+.046*i,.034+j*.019],.021,j%2?gold:dark,PLATE,.027)
  }
  for(let j=0;j<3;j++){
   const x=s*(.206+j*.018);
   shape(g,x,.491-j*.051,.007,.147,.087,.167,j%2?dark:pale,PLATE,0,0,s*.31,2);
   strip(g,[x,.475,.05],[s*(.29+.056*j),.61+.047*j,.031],.041,dark,PLATE,.023)
  }
  const m=joint(a.limbs[s>0?1:0].hand,0,-.074);
  for(let j=0;j<4;j++){
   part(m,hoop(.032,16),0,0,0,.083+j*.018,.119+j*.018,.116,j===1?light:pale,j===1?'lit':PLATE,0,j*.7,j*.9);
  }
  shape(m,0,0,0,.031,.091,.046,light,'lit');mergeRigid(m)
 }
 for(let j=0;j<5;j++)part(h,hoop(.019,32),0,.078,.181,.222+j*.017,.25+j*.018,.188,j===i?light:gold,j===i?'lit':PLATE,.317,0,0);
 mergeRigid(h);mergeRigid(g);
 const field=joint(effects);
 for(let j=0;j<3;j++)part(field,hoop(.018,36),0,0,0,.69-j*.117,.69-j*.117,.69,light,'lit',0,j*.76,.64*j);
 field.visible=false;
 const warning=part(effects,hoop(.014,64),0,0,0,1,1,1,light,'lit',PI/2);warning.visible=false;
 return {...a,field,warning,light}
}
function setUpArena(){
 const rows=[
  ['迟到的引路人',-10.75,20.63,61,43,16,1.23,2.36,1.63,71,11,1.051],
  ['遗落的点名册',12.01,5.58,83,59,21,.941,2.87,2.15,92,16,1.09],
  ['钟下的执勤者',-5.82,-6.99,125,78,29,.79,3.17,2.53,133,26,1.239]
 ];
 for(let i=0;i<rows.length;i++){
  const [name,x,z,life,stance,power,prepare,reach,pace,reward,chips,size]=rows[i];
  enemies.push({...usher(i),name,life,stance,power,prepare,reach,pace,reward,chips,size,id:'watch'+i,home:V(gateX+x,.091,gateZ+z),radius:.372,alert:[6.35,7.8,8.66][i]})
 }
 enemies.push(Object.assign(guardian,{id:'guardian',name:'书院学长',life:252,stance:112,power:48,prepare:1.26,reach:4.84,pace:2.81,reward:450,chips:174,radius:.696,size:1.78,alert:12.4,light:0xff9359}));
 clearArena(true)
}
function resetEnemy(e){
 Object.assign(e,{active:false,wind:0,cd:.37,hit:0,stun:0,hp:e.life,poise:e.stance,quiet:0,fade:0});
 e.g.scale.setScalar(e.size);e.g.rotation.z=0;e.g.position.copy(e.home);
 e.g.rotation.y=e===guardian?PI*1.51:e===enemies[0]?3.96:PI;
 e.warning.visible=e.field.visible=e.g.visible=e.shade.visible=false
}
function clearArena(refill=false){
 for(let e of enemies)if(refill||e.hp>0)resetEnemy(e);
 duel.focus=null;
 if(refill){duel.heals=3;jumpCancel()}
}
function guardianTick(dt){
 const P=player.pos;
 for(let e of enemies){
  const boss=e===guardian,b=e.g.position,d=P.distanceTo(b),homeD=P.distanceTo(e.home);
  e.warning.visible=e.field.visible=false;
  const nearby=level===0&&homeD<(boss?95:57)&&(!boss||!save.flags.guardian);
  if(e.fade>0){
   e.fade=max(0,e.fade-dt);
   e.g.scale.y=e.size*smooth(e.fade/.63);e.g.rotation.z=-.52*(1-e.fade/.63);
   e.g.visible=e.fade>0;e.shade.visible=false;continue
  }
  if(!nearby||(save.peace&&!boss)||e.hp<=0){
   if(e.active)resetEnemy(e);
   e.g.visible=e.shade.visible=false;continue
  }
  e.g.visible=e.shade.visible=true;
  const was=e.active;
  const peaceful=save.peace||abs(P.y-b.y)>3.77||ride;
  const chase=e.alert+(was?(boss?6.31:4.63):0);
  e.active=!peaceful&&homeD<chase&&d<chase+1.5;
  let moving=false;
  if(!e.active){
   if(was)resetEnemy(e);
   e.g.visible=e.shade.visible=true;
   animatePerson(e,clockTime,0);continue
  }
  e.quiet+=dt;e.hit=max(0,e.hit-dt);
  if(e.stun>0){
   e.stun=max(0,e.stun-dt);
   if(!e.stun)e.poise=e.stance;
   animatePerson(e,clockTime);
   e.chest.rotation.x=-.93;e.body.position.y=.71;
   for(let {knee,hip} of e.limbs){hip.rotation.x=1.101;knee.rotation.x=-1.58}
   continue
  }
  if(e.quiet>4.1)e.poise=min(e.stance,e.poise+dt*13);
  if(!was&&homeD>e.alert-.86)battleLine('游影醒来　·　按鼠标中键锁定');
  let fury=boss&&e.hp<e.life*.5;
  const reach=fury?6.35:e.reach;
  e.cd=max(0,e.cd-dt);
  if(e.wind<=0){
   e.g.rotation.y=approachAngle(e.g.rotation.y,atan2(b.x-P.x,b.z-P.z),5.51,dt);
   if(d>reach*.66&&e.hit<.14){
    let k=min(dt*(fury?3.56:e.pace)/d,1);
    b.x+=k*(P.x-b.x);b.z+=k*(P.z-b.z);separate(b,e.radius,0);moving=true;
    b.y=elevation(b.x,b.z,b.y,0)
   }else if(d<.74&&d>.001){
    const m=dt*3;
    b.x+=m*(b.x-P.x)/d;b.z+=m*(b.z-P.z)/d;separate(b,e.radius,0)
   }
   if(d<reach*.874&&!e.cd&&!blockedPath(b,P)){
    e.wind=e.prepare;e.blast=b.clone();e.radiusNow=reach;
    sound('warn')
   }
  }else{
   const progress=1-e.wind/e.prepare;
   e.wind=max(0,e.wind-dt);
   e.warning.visible=true;e.warning.position.copy(e.blast);e.warning.position.y+=.076;
   e.warning.scale.setScalar(e.radiusNow);
   e.field.position.copy(b);e.field.position.y+=e.size*1.32;
   e.field.scale.setScalar(1.46-progress*.79);
   e.field.visible=true;e.field.rotation.y=clockTime*4.1;
   if(e.wind<=0){
    e.warning.visible=false;
    wave(e.blast,e.radiusNow,e.light,.317);
    e.cd=fury?1.14:boss?1.83:1.51;
    if(d<e.radiusNow&&!blockedPath(e.blast,P))incoming(e);
    sound('boom')
   }
  }
  animatePerson(e,clockTime*5.34,moving?.71:0,0,0,0,e.wind>0?1.21-e.wind/e.prepare*.84:0);
  e.chest.rotation.x-=e.hit*1.306;
  if(fury&&e.wind<=0){e.field.visible=true;e.field.position.copy(b);e.field.position.y+=2.37;e.field.rotation.y=clockTime*2.3}
 }
}
function placeRelics(){
 const ids=['H1','E4','E13','F17','C17','H5'],books=['south','E12','H6','E1','E6','C19'];
 for(let i=0;i<6;i++){
  const b=estate.get(ids[i]),c=estate.get(books[i]);
  const p=globalAt(b,b.entryAt+3.75,b.d*.5+2.34,.122);
  const q=i===0?V(gateX+3.95,.117,gateZ+21.15):globalAt(c,c.entryAt-4.23,c.d*.5+2.22,.13);
  poi('cache','s'+i,origins[i][4]+'行装',p.x,p.z,'',p.y,{where:b.name});
  poi('cache','j'+i,journals[i][1],q.x,q.z,journals[i][0],q.y,{where:c?.name||'一号门外 · 余烬南侧'})
 }
}


// ---- 16-studio.js ----
// Inventory and enrolment share the actual, animated in-world model.
const fitting={scene:null,preview:null,role:0,sex:0,slot:0,pick:0,yaw:.34,pitch:.045,zoom:0,drag:null,helm:false,from:'play'};
function inStudio(){return phase==='outfit'||phase==='identity'||phase==='portrait'}
function buildStudio(){
 const s=fitting;
 s.scene=new T.Scene();s.cam=new T.PerspectiveCamera(31,1,.029,31);
 const mat=new T.ShaderMaterial({
  uniforms:{time:{value:0},ratio:{value:1},pivot:{value:new T.Vector2()},glow:{value:V()}},
  depthTest:false,depthWrite:false,
  vertexShader:'varying vec2 st;void main(){st=uv;gl_Position=vec4(position.xy,1.,1.);}',
  fragmentShader:shaderHead+`
  uniform float time,ratio;
  uniform vec2 pivot;
  uniform vec3 glow;
  varying vec2 st;
  float stroke(float x,float w){return 1.-smoothstep(.0,w,abs(x));}
  void main(){
   vec2 q=(st-pivot)*vec2(ratio,1.);
   float d=length(q),a=atan(q.y,q.x);
   float smoke=fbm(q*5.2+vec2(.009*time,.053*time));
   float r=length(q*vec2(1.52,.9));
   float arch=pow(max(0.,1.-r),3.);
   vec3 silver=vec3(.245,.286,.305);
   vec3 ink=vec3(.041,.051,.066);
   vec3 c=mix(ink,mix(silver,glow*.47,.26),arch*(.68+.76*smoke));
   c+=vec3(.061,.052,.043)*(smoke-.44);
   float sigil=stroke(d-.374,.0013)+.61*stroke(d-.367,.001)+.31*stroke(d-.429,.001);
   sigil+=stroke(d-.431,.0025)*pow(.5+.5*cos(96.*a+.065*time),4.);
   sigil+=.84*stroke(d-.391,.025)*pow(.5+.5*cos(48.*a+.03*time),256.);
   for(int i=0;i<3;i++){
    float u=a+float(i)*1.0472+.03*sin(.117*time);
    sigil+=.5*stroke(length(vec2(.783*cos(u),2.1*sin(u)))*d-.356,.002);
   }
   c+=vec3(.152,.133,.091)*sigil*(.32+smoke*.43);
   for(int j=0;j<2;j++){
    vec2 h=q*vec2(16.,11.)+vec2(float(j*31),time*(-.2-.15*float(j)));
    vec2 b=floor(h);
    vec2 sub=vec2(noise(b+11.63),noise(b*.793+1.11));
    float radius=length(fract(h)-sub);
    c+=pow(max(0.,1.-radius*13.),4.)*glow*.586*step(.51,sub.x);
   }
   float f=st.y-.093;
   c+=vec3(.095,.079,.06)*exp(-53.*abs(f)-5.*abs(q.x))*noise(st*48.);
   gl_FragColor=vec4(c,1.);
  }`
 });
 const backdrop=new T.Mesh(new T.PlaneGeometry(2,2),mat);
 backdrop.frustumCulled=false;backdrop.renderOrder=-1000;s.scene.add(backdrop);
 s.mat=mat;
 s.shadow=shadowPlane(1.33,.74,.84,s.scene);s.shadow.position.set(0,.019,.032)
}
// A turntable preview uses the live outfit and the same pose functions as
// the field, but its clock and inputs are independent of the battle state.
const frameNames=['全身','半身','面容','靴履'],reelNames=['静立','行走','奔跑','翻滚','格挡','轻击','重击'];
function mirrorMenu(){
 const s=fitting,r=record();
 const tab=(label,i,k,v)=>badge(k+':'+i,label,i===v);
 return '<div class="glassName"><small>行 装　 /　'+runeNum(s.role)+'</small><b>'+origins[s.role][0]+'　·　'+(r.sex?'女':'男')+'</b><span>'+itemText(0,r.gear[0])+'</span></div>'+
  '<div class="glassExit">'+btn('veilHat',s.covered?'隐藏头饰':'试戴头饰')+btn('closeStudio','返回游戏')+'</div>'+
  '<div class="glassCamera" role="group" aria-label="观察部位">'+btn('angle:-1','‹')+frameNames.map((x,i)=>tab(x,i,'focusPart',s.zoom)).join('')+btn('angle:1','›')+'</div>'+
  '<div class="glassControls"><div class="glassReel" role="group" aria-label="动作预览">'+
   reelNames.map((x,i)=>tab(x,i,'perform',s.mode)).join('')+'</div>'+
   '<div class="glassRange">'+btn('performHold','暂停')+'<input type="range" id="studyTime" min="0" max="1000" value="0" step="1" aria-label="动作进度">'+btn('performRate','1 ×')+'</div></div>'
}
function motionDuration(){
 const t=arms[hero.weapon][4];
 return [5.3,1.13,.52,.59,1.11,t,t*1.24+.254][fitting.mode]
}
function tickMirror(dt){
 const s=fitting;
 if(!s.hold){
  s.now+=dt*s.rate;
  s.fraction=(s.fraction+dt*s.rate/motionDuration())%1;
  $('studyTime').value=round(s.fraction*1000)
 }
}
function mirrorPose(){
 const s=fitting,t=s.fraction,j=s.mode,old=clockTime;
 clockTime=s.now;
 const guard=smooth(t/.166)*smooth((1-t)/.224),moving=j===1||j===2;
 hero.study={guard:j===4,pressure:guard,attack:j>=5?{length:1,age:t,flip:1,heavy:j===6}:null};
 try{
  animatePerson(hero,moving?t*TAU:0,j===1?.409:j===2?1:0,j===2?1:0,0,j===3?t:0)
 }finally{hero.study=null;clockTime=old}
}
function mirrorUpdate(){
 const s=fitting;
 for(const b of document.querySelectorAll('.glassReel button,.glassCamera button[data-cmd^="focusPart"]')){
  const [k,v]=b.dataset.cmd.split(':');
  const active=+v===(k==='perform'?s.mode:s.zoom);
  b.classList.toggle('chosen',active);b.setAttribute('aria-pressed',active)
 }
 document.querySelector('[data-cmd="performHold"]').textContent=s.hold?'播放':'暂停';
 document.querySelector('[data-cmd="performRate"]').textContent=s.rate+' ×';
 document.querySelector('[data-cmd="veilHat"]').textContent=s.covered?'隐藏头饰':'试戴头饰';
 $('studyTime').value=round(s.fraction*1000)
}
function mirrorCmd(k,v){
 const s=fitting;
 if(k==='perform'){
  s.mode=+v;s.fraction=0;s.hold=false;
  s.zoom=s.mode?0:2;
  if(s.mode===3&&abs(s.yaw)<.56)s.yaw=1.128;
  if(s.mode===4&&s.yaw>0)s.yaw=-.468
 }else if(k==='performHold'){s.hold=!s.hold}
 else if(k==='performRate'){s.rate=s.rate===1?.5:s.rate===.5?.25:1}
 else if(k==='focusPart'){s.zoom=+v}
 else if(k==='veilHat'){
  const r=record(),gear=[...r.gear];
  s.covered=!s.covered;
  gear[1]=s.covered?(gear[1]<0?s.role:gear[1]):-1;
  dress(hero,{...r,gear})
 }else return;
 mirrorUpdate()
}
function mirrorLens(o){
 const s=fitting,short=innerHeight<553,ratio=innerWidth/innerHeight;
 const high=s.covered&&(record().gear[1]<0?s.role:record().gear[1])===0;
 const head=hero.head.localToWorld(V(0,high?.024:-.02,-.032));
 const feet=s.zoom===3,upper=s.zoom===1,face=s.zoom===2;
 const mode=s.mode;
 const target=face?head:feet?V(0,.244*o.scale.y,-.054):
  upper?hero.chest.localToWorld(V(0,.404,-.044)):V(0,[.902,.878,.871,.804,.994,.986,1.283][mode]*o.scale.y,0);
 const far=hero.weapon===2||hero.weapon===1||hero.weapon===6;
 const r=face?(high?.936:s.covered?.814:.768):feet?(mode?2.16:1.444):upper?2.39:[4.474,4.81,4.851,4.928,5.021,5.645,6.91][mode]+(far?.536:0);
 const fit=max(1,(face?.797:feet?1.1:mode?.936:.73)/ratio);
 return {target,r:r*fit*(short?1.17:1),pivot:[.5,short?.53:.529]}
}
function drawStudio(){
 const s=fitting,o=hero.g;render.info.reset();
 if(!s.scene)buildStudio();
 const mat=s.mat.uniforms,c=s.cam,portrait=phase==='portrait',big=innerWidth>=721||innerWidth>innerHeight*1.14;
 const width=innerWidth,height=innerHeight;
 const ratio=width/height;
 let pivot=[big?.283:.5,big?.513:.785];
 const portraitMode=s.zoom===2,mid=s.zoom===1;
 const oldPos=o.position.clone(),e=o.rotation.clone(),show=o.visible;
 s.scene.add(o);o.position.set(0,0,0);o.rotation.set(0,0,0);o.visible=true;
 renderFace(hero,true);if(portrait)mirrorPose();else animatePerson(hero,0);o.updateMatrixWorld(true);
 let target=portraitMode?hero.head.localToWorld(V(0,-.026,-.032)):V(0,mid?1.362*o.scale.y:.94*o.scale.y,0);
 let r=(portraitMode?.752:mid?1.904:hero.weapon===2?4.333:4.052)*(portrait||big?1:2.38)*max(1,(big&&!portrait?.95:.571)/ratio);
 if(portrait)({target,r,pivot}=mirrorLens(o));
 const ca=s.yaw,b=s.zoom===3?.26+s.pitch:portraitMode?min(.75,s.pitch+.073+.244*abs(sin(ca))):s.pitch;
 c.fov=portraitMode?30:31;c.aspect=ratio;
 c.setViewOffset(width,height,(.5-pivot[0])*width,(pivot[1]-.5)*height,width,height);
 c.position.copy(target).add(V(-sin(ca)*cos(b),sin(b),-cos(ca)*cos(b)).multiplyScalar(r));c.lookAt(target);c.updateProjectionMatrix();c.updateMatrixWorld();
 mat.ratio.value=ratio;mat.time.value=portrait?s.now:clockTime;mat.pivot.value.set(...pivot);
 mat.glow.value.set(...rgb(origins[hero.origin][8]));
 const keep={};
 for(let k of ['uNight','uDusk','uBasement','uMist','dayLight','sunlight','emitter','walker'])if(U[k])keep[k]=U[k].value;
 U.uTime.value=mat.time.value;U.uNight.value=0;U.uDusk.value=0;U.uMist.value=.0003;
 U.uBasement.value=0;U.dayLight.value=V(.741,.693,.67);
 U.sunlight.value=V(.62,.81,-.43).normalize();U.walker.value=V();
 for(let j=0;j<10;j++){
  const p=U.emitters.value[j],r=U.radiance.value[j];
  if(j===0){p.set(-1.86,2.59,1.29,5);r.set(.686,.79,.939)}
  else if(j===1){p.set(1.51,2.767,-1.036,4.6);r.set(.581,.443,.293)}
  else{p.set(0,0,0,0);r.set(0,0,0)}
 }
 render.setRenderTarget(frameRT);render.render(s.scene,c);
 finishFrame(true);
 for(let k in keep)U[k].value=keep[k];
 actors.add(o);o.position.copy(oldPos);o.rotation.copy(e);o.visible=show
}
const runeNum=i=>['Ⅰ','Ⅱ','Ⅲ','Ⅳ','Ⅴ','Ⅵ','Ⅶ'][i];
const badge=(tag,t,active=false,extra='')=>'<button data-cmd="'+tag+'" aria-pressed="'+active+'" class="'+(active?'chosen':'')+'">'+t+(extra?'<small>'+extra+'</small>':'')+'</button>';
function stagePanel(kind,kick,title,html){
 phase=kind;unlock();$('home').hidden=$('region').hidden=$('hud').hidden=true;
 $('msg').textContent='';let menu=$('menu');menu.hidden=false;menu.className='atelier '+kind;
 const a=kind==='portrait';
 menu.innerHTML='<div id="turntable" aria-label="拖动旋转角色">'+(a?mirrorMenu():'<div class="studioTools">'+
  btn('angle:-1','‹')+btn('lens',['全身','半身','面容'][fitting.zoom]+'　＋')+btn('angle:1','›')+
  (kind==='identity'?btn('hat',fitting.helm?'隐藏头饰':'试戴头饰'):'')+'</div>')+'</div>'+
  (a?'':'<article><header>'+signet+'<div><div class="eyebrow">'+kick+'</div><h2>'+title+'</h2></div><button class="close" data-cmd="closeStudio" aria-label="返回">×</button></header>'+html+'</article>');
 let dial=$('turntable'),s=fitting;
 dial.onpointerdown=e=>{
  if(e.button!==0||e.target.closest('button,input'))return;
  dial.setPointerCapture(e.pointerId);s.drag=[e.clientX,e.clientY,s.yaw,s.pitch,e.pointerId]
 };
 dial.onpointermove=e=>{
  if(!s.drag||s.drag[4]!==e.pointerId)return;
  if(!e.buttons){s.drag=null;return}
  const [x,y,a,b]=s.drag;
  s.yaw=a+(e.clientX-x)*.013;s.pitch=clamp(b+(e.clientY-y)*.007,-.37,.56)
 };
 dial.onlostpointercapture=dial.onpointerup=dial.onpointercancel=()=>s.drag=null;
 dial.onwheel=e=>{e.preventDefault();zoomStudio(clamp(s.zoom+(e.deltaY<0?1:-1),0,2))};
 if(a)$('studyTime').oninput=e=>{s.fraction=Number(e.target.value)/1000;s.hold=true;s.now=motionDuration()*s.fraction;mirrorUpdate()};
 drawStudio()
}
function zoomStudio(to){
 fitting.zoom=to;
 if(phase==='portrait'){mirrorUpdate();return}
 const b=document.querySelector('[data-cmd="lens"]');if(b)b.textContent=['全身','半身','面容'][to]+'　＋'
}
function studioOpen(mode,slot=0){
 const s=fitting;
 Object.assign(s,{role:record().role,sex:record().sex,from:phase,slot,pick:record().gear[slot],yaw:.351,pitch:.044,zoom:mode==='portrait'?2:0,helm:false});
 if(mode==='identity'){wasHome=true;identityMenu()}
 else if(mode==='portrait'){
  Object.assign(s,{mode:0,now:0,fraction:0,hold:false,covered:record().gear[1]>=0,rate:1});
  stagePanel('portrait')
 }
 else outfitMenu()
}
function leaveStudio(){
 let s=fitting;
 dress(hero,record());s.drag=null;
 if(s.from==='title'||phase==='identity'){
  hideMenus();wasHome=false;phase='title';$('home').hidden=false;$('hud').hidden=true;titleCamera();drawFrame();return
 }
 animatePerson(hero,player.stride);followCam(0,true);visualTick(0);drawFrame();
 if(s.from==='rest')fireMenu();
 else if(s.from==='pause')pauseMenu();
 else resume(false)
}
function identityMenu(){
 const s=fitting,x=origins[s.role],saved=readSlot(s.role,s.sex),r=saved?.rpg||birth(s.role,s.sex);
 s.wasSaved=!!saved;s.preview={...r,gear:[...r.gear]};if(s.helm)s.preview.gear[1]=s.preview.gear[1]<0?s.role:-1;
 dress(hero,s.preview);
 let roleButtons=origins.map(([name],i)=>badge('role:'+i,runeNum(i)+'　'+name,i===s.role)).join('');
 stagePanel('identity','A R R I V A L　 /　 0'+(1+s.role),'选择出身',
  '<div class="roles">'+roleButtons+'</div><div class="sex">'+badge('sex:0','男',!s.sex)+badge('sex:1','女',!!s.sex)+'</div>'+
  '<div class="bio"><div><b>'+x[0]+'</b>　'+x[9]+'</div><span>等级 '+r.lvl+'</span></div>'+
  '<p class="flavor">'+x[1]+'</p><div class="metrics">'+r.stats.map((v,i)=>'<div>'+statsCN[i]+'<b>'+v+'</b></div>').join('')+'</div>'+
  '<div class="armTitle"><div>初始装备</div><div>'+arms[s.role][0]+'　/　'+x[4]+'</div></div>'+
  '<p class="note">'+(saved?'这个角色已有存档。将从上次的余烬继续。':'从一号门外苏醒。每个出身与性别的进度单独保存。')+'</p>'+
  btn('choose',saved?'继续这段旅程':'踏入云谷','primary proceed'))
}
function itemDesc(j,i){
 if(i<0)return '移除此栏装备，保留基础衣物。';
 return j===0?arms[i][9]:j===5?journals[i][2]:origins[i][4]+'套装　·　'+origins[i][0]+'的旧物，所有出身和性别均可穿戴。'
}
function outfitMenu(){
 const s=fitting,r=record(),j=s.slot,i=s.pick,v=r.gear[j],selected=v===i;
 s.preview={...r,gear:[...r.gear]};s.preview.gear[j]=i;
 dress(hero,s.preview);
 let available=j===0?r.arms:j===5?r.titles:r.sets;
 const candidate=numbers(s.preview),delta=['light','heavy','stagger','guard'].map((k,l)=>{
  let change=candidate[k]-vitals[k];
  return '<div>'+['轻击','重击','削韧','减伤'][l]+' <b class="'+(change===0?'':change>0?'more':'less')+'">'+(l===3?(candidate.guard*100).toFixed(1)+'%':candidate[k])+(change===0?'':change>0?' ↑':' ↓')+'</b></div>'
 }).join('');
 stagePanel('outfit','E Q U I P M E N T　 /　 '+origins[r.role][0]+'　'+(r.sex?'女':'男'),'背包　<span class="lvl">等级 '+r.lvl+'</span>',
  '<div class="slots">'+equipSlots.map((n,k)=>badge('slot:'+k,n,k===j,itemText(k,r.gear[k]))).join('')+'</div>'+
  '<div class="armTitle"><div>'+equipSlots[j]+'　/　'+available.length+' 件</div><div>'+r.xp+' EXP　　遗识 '+r.echo+'</div></div>'+
  '<div class="items">'+(j?[...available,-1]:available).map(id=>badge('preview:'+id,(id===v?'◆　':'')+itemText(j,id),i===id)).join('')+'</div>'+
  '<p class="note" id="itDesc">'+(available.length||j!==5?itemDesc(j,i):'在一号门外，余烬南面有本泛蓝光的期刊。')+'</p>'+
  '<div class="metrics battle">'+delta+'</div><div class="armTitle"><div>翻滚无敌　'+round(candidate.inv*1000)+' ms</div><div>完美格挡　'+round(candidate.perfect*1000)+' ms</div></div>'+
  '<div class="studioActions">'+btn(selected?'closeStudio':'wear',selected?'完成':'确定'+(i<0?'卸下':'装备'),'primary')+btn('atlas','寻物线索')+'</div>')
}
function atlas(){
 dress(hero,record());
 const c=points.filter(p=>p.type==='cache').sort((a,b)=>b.id.localeCompare(a.id));
 panel('atlas','R E M N A N T S','散落的行装与期刊','<div class="twocol">'+['s','j'].map(prefix=>'<section><h3>'+(prefix==='s'?'行装与武器':'期刊')+'</h3>'+list(...c.filter(p=>p.id[0]===prefix).map(p=>btn('guide:'+p.id,p.title+(record().claimed[p.id]?'　✓':'')+'<small class="relicPlace">'+p.where+'</small>')))+'</section>').join('')+'</div><p class="muted">点击条目，在罗盘上标记它的位置。套装包含武器、头盔、上衣、裤子与鞋子。</p>','wide','backBag')
}
function studioCmd(k,v){
 const s=fitting;
 if(phase==='portrait')mirrorCmd(k,v);
 if(k==='identity')studioOpen('identity');
 if(k==='bag')studioOpen('outfit');
 if(k==='portrait')studioOpen('portrait');
 if(k==='closeStudio')leaveStudio();
 if(k==='role'||k==='sex'){s[k]=+v;identityMenu()}
 if(k==='choose'){
  takeIdentity(s.role,s.sex);
  if(s.helm)equip(1,s.preview.gear[1]);s.helm=false;
  labelStart()
 }
 if(k==='hat'){s.helm=!s.helm;identityMenu()}
 if(k==='lens')zoomStudio((s.zoom+1)%3);
 if(k==='angle')s.yaw+=.46*Number(v);
 if(k==='slot'){s.slot=+v;s.pick=record().gear[s.slot];outfitMenu()}
 if(k==='preview'&&owned(s.slot,+v)){s.pick=+v;outfitMenu()}
 if(k==='wear'&&equip(s.slot,s.pick))outfitMenu();
 if(k==='atlas')atlas();
 if(k==='backBag')outfitMenu();
 if(k==='guide'){
  const p=points.find(p=>p.type==='cache'&&p.id===v);if(!p)return;
  setMarker(p.pos.x,p.pos.z,p.title,0);resume();toast('已标记　'+p.title)
 }
}


// ---- 18-anatomy.js ----
// Facial sculpture in millimetres, measured from the interocular plane.
// The entire cranium, nose, lips and jaw are continuous. Coordinates for the
// pigment sampler are independent from the geometry. No scan is imported.
const mm=.001;
function hermiteSection(rows,y){
 let j=0;while(j<rows.length-2&&y>rows[j+1][0])j++;
 const A=rows[max(0,j-1)],B=rows[j],C=rows[j+1],D=rows[min(rows.length-1,j+2)],n=C[0]-B[0];
 const t=clamp((y-B[0])/n),t2=t*t,t3=t*t2,ans=[];
 for(let i=1;i<C.length;i++){
  const u=(C[i]-A[i])*n/(C[0]-A[0]),v=(D[i]-B[i])*n/(D[0]-B[0]);
  ans.push(B[i]*(1+2*t3-3*t2)+C[i]*(3*t2-2*t3)+u*(t3-2*t2+t)+v*(t3-t2))
 }
 return ans
}
const headSections=[
 // elevation, half breadth, frontal extent, occipital extent, side centre, roundness
 [-112,.3,-77.8,-77.28,-77.45,2],
 [-110,13.71,-86.9,-61.42,-70.94,2.48],
 [-107,23.11,-91.38,-44.24,-55.19,2.55],
 [-102,32.61,-93.61,-28.22,-43.6,2.34],
 [-98,40.26,-93.24,-15.21,-31.62,2.09],
 [-93,47.41,-91.18,1.26,-28.32,2.13],
 [-87,53.58,-90.6,14.32,-24.95,2.21],
 [-80,58.98,-92.1,26.11,-18.1,2.29],
 [-74,61.66,-93.23,36.6,-14.33,2.31],
 [-63,65.41,-93.16,48.23,-8.42,2.26],
 [-50,67.41,-91.75,64.58,-3.61,2.28],
 [-38,69.66,-91.42,78.35,-1.17,2.39],
 [-25,72.01,-91.49,89.1,-.74,2.45],
 [-14,73.91,-91.53,95.13,-.31,2.36],
 [0,73.91,-91.32,100.96,.72,2.31],
 [14,73.32,-93.72,103.31,1.47,2.27],
 [26,73.46,-92.911,103.7,2.85,2.37],
 [45,73.75,-88.3,99.23,4.5,2.32],
 [59,71.14,-84,93.2,6.73,2.22],
 [76,64.91,-75.12,82.24,8.1,2.14],
 [89,53.724,-60.43,69.61,8.31,2.1],
 [102,34.29,-39.31,50.4,8.71,2],
 [109,17.14,-16.74,33.62,8.41,2],
 [111.22,.43,8.,8.69,8.35,2]
];
const gauss=(a,b,w,h)=>exp(-((a/w)**2+(b/h)**2));
function eyeLine(d,s){
 const u=clamp((d-15.22)/31.56),f=pow(max(0,sin(u*PI)),.77);
 let mid=-1.733+u*3.41+.262*s-.53*pow(1-u,4);
 return {u,top:mid+f*(4.39-.746*u-.196*s),bottom:mid-f*(2.755+.325*sin(u*PI)-.1*s),mid}
}
function lipLine(x){
 const f=clamp(abs(x)/25.42),p=(1-f**1.67),bow=exp(-(((f-.254)/.181)**2));
 const cent=-66.46-1.771*f*f+.51*cos(f*PI*1.98)-.32*sin(x*.21)-.61*sin(x*.041);
 return {cent,top:cent+p*(6.93+1.766*bow),bottom:cent-p*(8.356-1.97*f)}
}
function facialRelief(x,y){
 const q=abs(x),s=x>0?1:-1,l=q-31.48;
 const g=(a,b,w,h)=>gauss(q-a,y-b,w,h);
 // Supersciliary ridge, glabella and temporal fossa.
 let ridge=5.62*gauss(l,y-14.72-l*.101,26.14,7.16)
          +2.31*g(9.26,11.17,8.81,12.2)-2.39*g(67.11,6,11.4,25)
          -.842*g(5,24,1.95,10.2);
 const e=eyeLine(q,s),t=clamp(4*e.u*(1-e.u));
 // Leave the deepest part of the orbital bowl behind the cornea.
 let orbit=-7.46*gauss(l,y-1.42-l*.122,19.7,9.41)-1.23*g(17,-1.35,4.16,6.6);
 orbit+=t*(-1.37*gauss(0,y-e.top-2.2,1,1.36)+1.75*gauss(0,y-e.bottom+2.3,1,2.1)
          -.83*gauss(0,y-e.bottom+6.31,1,1.46));
 let cheek=5.76*gauss(q-48.7,y+21.33-(q-44)*.357,18.9,13.21)
          +1.32*g(34.11,-30.32,19.27,17.9)-3.47*g(54.76,-48.9,12.28,17.24)
          +1.84*g(53.66,-69.8,11.49,14.61)-1.61*g(26.7,-12,9.1,4.97);
 // Nasal root, dorsum, bony side planes and distinct lower lateral cartilages.
 let nasal=3.45*g(0,4.44,8.84,16.81)+9.68*g(0,-17.33,8.53,21.21)+4.3*g(0,-23.32,15.32,18.38)
          +12.97*g(0,-31.44,10.38,8.7)+1.16*g(4.24,-33,3.75,5.18)
          +8.615*g(12.54,-36.58,6.32,6.987)+4.52*g(0,-40.62,3.5,5.16)
          -2.78*g(8.43,-39.66,4.14,2.839)-1.78*g(18.316,-38.23,2.14,6.93);
 let corner=18.77+(-41-y)*.423;
 cheek+=-1.095*gauss(q-corner,y+54.76,2.11,13.21)+1.57*gauss(q-corner-5.61,y+45,4.13,12.12);
 const line=lipLine(x),z=y-line.cent;
 let lips=3.15*g(0,-61.714,23.576,12.14)+1.37*g(4.87,-52.58,2.6,7.71)-.66*g(0,-53,3.44,6.49)
          +4.03*gauss(q,z-3.25,18.91,3.56)+4.28*gauss(q,z+4.14,16.42,4.03)
          -1.276*gauss(q,z,19.71,.86)-1.69*g(25,-67,4.38,4.73)
          -1.91*g(0,-79.21,16.58,4.682)+3.51*g(0,-97,19.821,10.42);
 let asym=.426*sin(.074*x+.024*y)+.36*g(24+s*3,-58,4.31,5.78)+.254*sin(.136*x)*sin(.094*y);
 return ridge+orbit+cheek+nasal+lips+asym
}
function cheekZ(x,y,section=hermiteSection(headSections,y)){
 const [width,front,back,cz,p]=section;
 let f=clamp(abs(x)/width);
 return cz+(front-cz)*sqrt(max(0,1-pow(f,p)))-facialRelief(x,y)*smooth((1-f)*8.1)
}
function skullPoint(a,y){
 const s=hermiteSection(headSections,y),x=s[0]*sin(a),c=cos(a);
 return [x,y,c>0?cheekZ(x,y,s):s[3]-(s[2]-s[3])*c]
}


// ---- 18-character.js ----
// A single articulated base with persistent sockets. A slot owns meshes on
// several bones, so swapping boots does not regenerate the face or torso.
function sculptNeck(chest){
 const pos=[],idx=[],uv=[],pairs=[],delta=[],kind=[],n=62;
 for(let j=0;j<=32;j++)for(let i=0;i<=n;i++){
  const v=j/32,u=i/n,a=TAU*u,y=.486+v*.221;
  const chord=gauss(abs(a-PI)-.376-v*.986,0,.166,1);
  const r=.051+.043*(1-v)**3+.013*v**4+.004*chord+.002*cos(2*a+v*.6);
  let larynx=gauss(a-PI,v-.583,.242,.115);
  pos.push(r*sin(a),y,.005-.017*v+(r+.007+.006*larynx)*cos(a));
  uv.push(u,v);pairs.push(0,0);delta.push(0,0,0);kind.push(6,1);
  let k=j*(n+1)+i;
  if(i&&j)idx.push(k-n-2,k-n-1,k,k-n-2,k,k-1)
 }
 dermalMesh(chest,pos,idx,uv,pairs,pairs,delta,kind)
}
function travelerRig(){
 const g=joint(actors),body=joint(g,0,.94),chest=joint(body),head=joint(chest,0,.716,-.024),limbs=[];
 const actor={g,body,chest,head,limbs,style:-1,shade:shadowPlane(1.34,1.09,.72),pieces:new Map(),faces:[],active:[],hair:[],cape:null};
 part(chest,profile([[-.112,.151,.115],[.022,.163,.12],[.173,.15,.115],[.254,.164,.129],[.363,.19,.139],[.431,.205,.134],[.49,.182,.108],[.52,.124,.086],[.545,.08,.065]],34),0,0,0,1,1,1,0x322e32,QUILT);
 sculptNeck(chest);
 for(let s of [-1,1]){
  const hip=joint(body,.1*s,.006,0),knee=joint(hip,0,-.441),arm=joint(chest,.215*s,.447),elbow=joint(arm,.017*s,-.306),hand=joint(elbow,0,-.277);
  const ankle=joint(knee,0,-.396,0),stock=joint(ankle);
  limbs.push({s,hip,knee,ankle,stock,arm,elbow,hand});
  const column=(bone,rows,c,m)=>part(bone,profile(rows,26),0,0,0,1,1,1,c,m);
  column(hip,[[-.47,.066,.068],[-.38,.075,.08],[-.218,.091,.103],[-.079,.096,.108],[.048,.093,.088]],0x3b3436,QUILT);
  column(knee,[[-.414,.053,.06],[-.311,.053,.066],[-.198,.073,.081,.013],[-.084,.069,.073],[.024,.064,.075]],0x362f32,HIDE);
  column(arm,[[-.344,.052,.054],[-.273,.061,.062],[-.19,.067,.073],[-.113,.076,.079],[-.026,.081,.086],[.046,.072,.068],[.079,.016,.024]],0x413a38,QUILT);
  column(elbow,[[-.297,.037,.041],[-.224,.041,.047],[-.078,.059,.059],[.018,.056,.052]],0x403638,HIDE);
  shape(hand,0,-.041,0,.034,.056,.053,0x3a302c,HIDE,0,0,0,3);
  for(let i=0;i<4;i++){
   for(let j=0;j<3;j++)shape(hand,(.022-.009*j*j)*s,-.069-.018*j,-.033+i*.022,.0128,.019,.0122,0x493737,HIDE,.097,.05,-.46*j*s,2)
  }
  shape(hand,-.026*s,-.051,-.035,.017,.042,.019,0x463432,HIDE,-.527,0,s*.17,2);
  lastedBoot(stock,s,-1)
 }
 mergeRigid(g);dress(actor,record());return actor
}
function portraitFor(a,sex){
 if(a.faces[sex])return a.faces[sex];
 const head=joint(a.head),female=!!sex,old=random;
 random=rng(917+sex*783);
 pilgrimHead(head,female);mergeRigid(head);
 const hair=head.children.filter(o=>o.name==='发束'),face=[],meshList=[];
 head.traverse(o=>{if(o.isMesh)meshList.push(o)});
 for(let mesh of meshList){
  if(!mesh.isMesh)continue;
  const geo=mesh.geometry,attr=geo.attributes.position;
  if(female){
   for(let i=0;i<attr.count;i++){
    let x=attr.getX(i)*1000,y=attr.getY(i)*1000,z=attr.getZ(i)*1000;
    let chin=smooth((-y-26)/55),mid=smooth((-z-16)/42);
    let brow=gauss(abs(x)-31,y-13.2,24,8.9);
    let nose=gauss(x,y+27,14,16);
    let cheek=gauss(abs(x)-42,y+18,22,19);
    let lips=gauss(x,y+65,23,8);
    if(z<10&&y<100){
     const eye=gauss(abs(x)-31,y,22,8.45);
     x*=1-.081*chin*mid-.018*mid-.072*nose;
     z+=mid*(3.52*nose+1.77*brow-1.93*cheek+2.46*chin-1.86*lips);
     y+=((chin*6.14+1.27*lips)+.114*y*eye+.221*(y+65)*lips)*mid
    }
    attr.setXYZ(i,x*.001,y*.001,z*.001)
   }
   geo.computeVertexNormals();geo.computeBoundingSphere()
  }
 }
 // Working copy for slider-free origin variants. Keep the neutral vertices
 // in model space so repeated fitting does not accumulate distortion.
 for(const mesh of meshList){
  if(!mesh.isMesh)continue;
  const g=mesh.geometry,p=g.attributes.position,ids=[];
  const seen=new Uint8Array(p.count),dermal=!!g.attributes.finishInfo;
  for(const i of g.index.array){
   if(seen[i])continue;seen[i]=1;
   if(p.getZ(i)<-.026&&p.getY(i)<.089&&p.getY(i)>-.122)ids.push(i)
  }
  if(!ids.length)continue;
  const base=new Float32Array(ids.length*3);
  for(let j=0;j<ids.length;j++){
   const i=ids[j];base[3*j]=p.getX(i)*1000;base[3*j+1]=p.getY(i)*1000;base[3*j+2]=p.getZ(i)*1000
  }
  face.push({base,ids:new Uint32Array(ids),p,g,dermal})
 }
 head.scale.set(female?.957:1,female?.979:1,1);
 random=old;return a.faces[sex]={head,hair,face,meshes:meshList}
}
// Jaw, face length, bridge, mouth width, cheek, brow and asymmetric fringe.
const features=[
 [0,0,0,0,0,0,0],
 [-.059,2.28,-2.3,-.045,.91,.96,-6.54],
 [.024,2.86,-2.14,.078,.13,-1.45,7.37],
 [.083,-1.89,.42,.089,-1.34,-1.806,3.9],
 [-.065,-3.52,2.04,.036,-2.182,.4,-3.69],
 [-.088,4.114,-1.79,-.073,3.647,-1.67,11.55]
];
function faceShape(shape,n){
 if((shape.form??0)===n)return;
 shape.form=n;const [breadth,height,saddle,smile,cheek,brow,part]=features[n];
 for(const {base,ids,p,g,dermal} of shape.face){
  for(let j=0;j<ids.length;j++){
   const x=base[j*3],y=base[j*3+1],z=base[j*3+2],a=abs(x);
   const front=smooth((-z-26)/44),jaw=smooth((-y-24)/52)*front;
   const c=front*gauss(a-43,y+26,21,17),nasal=front*gauss(x,y+26,12,19);
   const lips=front*gauss(x,y+64,34,10),supra=front*gauss(a-29,y-15,25,9);
   const hair=!dermal?front*smooth((-z-89)/8)*smooth((y+3)/24)*smooth((86-y)/19):0;
   p.setXYZ(ids[j],.001*(x*(1+breadth*jaw+smile*lips+.019*c*cheek)+hair*part),
    .001*(y-height*jaw+supra*brow-.33*hair*part),
    .001*(z+nasal*saddle+cheek*c+.71*supra*brow-abs(part)*.128*hair))
  }
  p.needsUpdate=true;
  if(dermal){const old=g.index;if(g.userData.sculpt)g.setIndex(g.userData.sculpt);g.computeVertexNormals();g.setIndex(old)}
 }
}
function socketSet(actor,j,i){
 const id=j+'/'+i,cache=actor.pieces;
 if(cache.has(id))return cache.get(id);
 const groups=[],get=(node)=>{let g=joint(node);groups.push(g);return g};
 const w={groups,cape:null,prop:null};
 const old=random;random=rng(7341+103*j+i);
 if(j===0){
  w.prop=get(actor.limbs[1].hand);relicModel(w.prop,i);
  w.prop.position.set(-.006,-.074,-.003)
 }else if(j===1){
  headpiece(get(actor.head),i)
 }else if(j===2){
  const chest=get(actor.chest);
  mantleCollar(chest,i);
  if(i===0){regalia(chest,null,false,0);w.cape=halfMantle(chest,false)}
  else{w.cape=coatArt(chest,i);w.hem=chest.children.find(o=>o.name==="下摆")}
  for(const limb of actor.limbs){
   const {s}=limb,arm=get(limb.arm),elbow=get(limb.elbow),hand=get(limb.hand);
   if(i===0)brigandine({s,arm,elbow,hand},false,2);
   else sleeveArt(arm,elbow,hand,s,i)
  }
 }else if(j===3||j===4)for(const limb of actor.limbs){
  const {s}=limb,hip=j===3?get(limb.hip):null,knee=j===4?get(limb.knee):null;
  if(i===0)brigandine({s,hip,knee},false,j);
  else if(j===3)trouserArt(hip,s,i);else bootArt(knee,s,i);
  if(j===4)lastedBoot(get(limb.ankle),s,i)
 }
 for(let g of groups)mergeRigid(g);
 random=old;cache.set(id,w);return w
}
function dress(a,r){
 for(let f of a.faces)if(f)f.head.visible=false;
 const face=portraitFor(a,r.sex);
 faceShape(face,r.role);
 face.head.visible=true;
 const female=!!r.sex,n=r.role;
 for(let h of face.hair)h.visible=![0,3,5].includes(r.gear[1]);
 const girth=[1,.973,.977,1.116,.947,.924][n],h=[1,.984,1.009,1.013,.984,.971][n]*(female?.96:1);
 a.g.scale.set(girth*(female?.912:1),h,female?.952:1);
 a.head.scale.set((female?1.054:1)/girth,1/h*(female?.986:1),1);
 a.head.position.y=.702-(n===2?.008:0)-(female?.009:0);
 a.head.scale.x*=[1,.977,.982,1.058,.961,.969][n];
 a.head.scale.y*=[1,1.018,1.02,.99,.97,1.03][n];
 a.sex=r.sex;a.origin=n;
 U.persona.value.set(r.sex,[0,.063,.925,.314,.023,.048][n],[.65,.862,.621,.357,.745,.428][n],n);
 for(let w of a.active)for(let q of w.groups)q.visible=false;
 a.active=[];a.cape=null;a.prop=null;a.hem=null;
 for(let j=0;j<5;j++){
  const i=r.gear[j];if(i<0)continue;
  const x=socketSet(a,j,i);
  a.active.push(x);for(let q of x.groups)q.visible=true;
  if(x.cape)a.cape=x.cape;if(x.prop)a.prop=x.prop;if(x.hem)a.hem=x.hem
 }
 for(const limb of a.limbs)limb.stock.visible=r.gear[4]<0;
 a.weapon=r.gear[0];a.triangles=0
}


// ---- 18-cloak.js ----
// Wind response is driven by the same stride and jump signals as the rig.
function mantleSurface(c,layer){
 return new T.ShaderMaterial({vertexShader:solidVS,fragmentShader:solidFS,uniforms:{...U,base:{value:colorV(c)},surfaceID:{value:CAPE},clothWind:{value:V(0,0,layer)}},defines:{MANTLE:1},side:T.DoubleSide})
}
function halfMantle(g,boss){
 const pieces=[];
 for(let layer=0;layer<3;layer++){
  const w=layer===0?98:72,h=34,ps=[],pattern=rng(83342+layer*53);
  let tear=Array.from({length:w+1},(_,i)=>.025*pattern()+.034*sin(2.1*i)+.023*cos(.51*i)+(i%15===3?.092:0));
  const field=(a,b,j)=>{
   let u=a-.5;
   const tail=[1.207,1.052,.781][layer];
   let widen=b*.37+.092*sin(PI*b);
   let x=-.191+(boss?.135:0)+(u*(layer===0?.208:layer===1?.156:.131))+(boss?.39:.0)*u+b*(u*.4-.139)+.017*sin(b*6+layer+a);
   if(layer===2)x-=b*.038;
   let y=.498-b*(tail-.13*abs(u*2)+.106*sin(u*6+layer)+layer*.039*u)+b**6*tear[j];
   let z=.129+.103*sin(a*PI*.8)-.046*(1-a)+.024*layer+.156*b+.083*sin(PI*b*.935)+(.026+.017*b)*sin(a*36+1.2*b+layer*.86)+.011*sin(a*65-3*b);
   return [x,y,z]
  };
  const c=boss?[0x633337,0x692e29,0x513538][layer]:[0x612e37,0x753641,0x463b42][layer];
  const cut=(a,b,x,y)=>{
   let k=sin(x*2.7+y*.45);
   if(b>.56&&x%19===4&&b>(.79+.17*cos(x)))return true;
   if(b>.78&&x%17===1&&k<.66)return true;
   if((b>.69||a<.043||a>.967)&&pattern()<.067)return true;
   if((a<.028||a>.971)&&k<-.38)return true;
   return false
  };
  const obj=loft(g,(a,b)=>field(a,b,round(a*w)),c,CAPE,w,h,cut);
  obj.userData.movable=true;obj.frustumCulled=false;
  obj.material=mantleSurface(c,layer);
  pieces.push(obj)
 }
 return (t,move,jump,tuck=0)=>{
  for(let j=0;j<pieces.length;j++){
   const piece=pieces[j];
   piece.scale.set(1-.24*tuck,1-.69*tuck,1-.36*tuck);
   piece.position.set(-.041*tuck,.489*(1-piece.scale.y),.044*tuck);
   piece.material.uniforms.clothWind.value.set(move*(1-tuck),jump,j)
  }
 }
}


// ---- 18-clothes.js ----
// Costume construction. Seam lines, edging, fasteners, panels and satchels
// are independent surfaces on the rig. The patterns fit both body types.
// Tailored standing collars close the space between the mantle and the jaw.
function mantleCollar(g,i){
 const [,,,,,fabric,metal,leather]=origins[i];
 const surface=(u,v)=>{
  const a=TAU*u,k=.105+.025*v+.003*sin(14*a+2*v)+.006*cos(6*a+v);
  return [k*sin(a),.591-.096*v+.017*cos(a)+.012*sin(a*2+v*1.16),(.87*k)*cos(a)]
 };
 loft(g,surface,leather,HIDE,71,16);
 for(let t of [.02,.081,.327])fillet(g,u=>surface(u,t),t===.02?.0034:.0017,t===.081?metal:i===0?0x572c35:fabric,t===.081?PLATE:QUILT,76,6);
 for(let s of [-1,1])for(let j=0;j<6;j++)rivet(g,surface(.5+s*(.031+.034*j),.173),.00198,metal)
}
function coatArt(g,i){
 const [,,,,,fabric,gold,dark,glow]=origins[i],long=i===2||i===1;
 const drape=[0,.43,.62,.227,.149,.263][i];
 const torso=g;
 g=joint(torso);g.name="下摆";
 const body=(a,v)=>{
  let q=(a-.5)*(TAU-.24-.68*v*v),x=sin(q),s=cos(q),y=.479-v*(.486+drape);
  let f=clamp((.48-y)*2),b=clamp(-y/.37),fold=.006*sin(19*q+v*1.48)+.012*(b+.09)*sin(q*26-v*2.16);
  let w=.212-.034*sin(PI*f)+.079*b+.019*f**3+fold;
  let d=.162-.031*sin(PI*f)+.057*b+.026*f**3+fold;
  return [x*w,y+.031*s*cos(q*2.1)+v**5*(.053*sin(9*q+i)+.021*cos(31*q+2*i))+.013*sin(6.3*q+v),d*s+.066*b]
 };
 loft(g,body,fabric,i===3?HIDE:QUILT,94,42,(u,v,j)=>v>.815&&v>.984-.116*sin(5*j+i)&&j%5===0);
 for(let u of [.003,.994,.023,.977])fillet(g,t=>body(u,t),.0036,i===5?dark:gold,HIDE,38);
 for(let v of [.014,.937])fillet(g,t=>body(t,v),.0033,gold,HIDE,89);
 if(i===2){
  for(let j=0;j<14;j++){
   let u=(j+.5)/14;
   fillet(g,t=>body(u+.019*sin(t*6.25),.53+t*.388),.0016,gold,PLATE,28);
   for(let s of [-1,1])for(let k=0;k<3;k++){
    fillet(g,t=>body(u+.019*sin(6.25*(k*.21+.2))+.016*s*sin(t*PI*.74),.877-k*.079-.051*t),.00139,gold,PLATE,12)
   }
  }
 }
 g=torso;
 if(i===5)for(let j=0;j<7;j++){
  let piece=(u,v)=>{let a=u*TAU;return [(.217-.019*cos(j)) * sin(a),.113+.047*j+.082*sin(a+j*.6)-v*.071,(.166+.005*j)*cos(a)]};
  loft(g,piece,j%3===1?0x4d3834:0x938277,QUILT,41,5);
  fillet(g,t=>piece(t,.923),.0024,0x4c3832,HIDE,37)
 }
 // Layered collars are offset at the clasp.
 for(let j=0;j<(i===4||i===2?7:4);j++){
  let rim=(u,v)=>{
   let a=u*TAU+v*.125,q=cos(2*a+j*.36),r=.17-.011*j+.017*v+.007*q;
   return [sin(a)*r,.511+j*.013+.026*sin(a+.4*j)+.033*cos(a)-.047*v+.006*q,cos(a)*(r-.024)+.009]
  };
  loft(g,rim,i===4?0x6d3846:i===1?0x424347:i===3?dark:fabric,QUILT,52,6);
  fillet(g,t=>rim(t,1),.0036,i===2?gold:dark,HIDE,46)
 }
 const lapel=(u,v,s)=>[s*(.1-.064*v+.055*u+.023*sin(v*7)),.55-.395*v-.022*u,-.135-.046*sin(PI*v)-.027*sin(PI*u)];
 for(let s of [-1,1]){
  const p=(u,v)=>lapel(u,v,s);
  loft(g,p,i===2?dark:fabric,QUILT,10,28);
  for(let a of [.084,.942])fillet(g,t=>p(a,t),.0026,gold,PLATE,27);
  for(let j=0;j<4;j++)rivet(g,p(.571,.27+j*.181),.0055);
  const x=.136*s;
  let h=-.025+(i===1?.296:.0);
  if(i!==5){
   part(g,cube(),x,h,-.154,.111,.131,.061,i===1?0x847a73:0x4c3428,HIDE,-.073,s*.164,s*.123);
   part(g,cube(),x,h+.037,-.188,.117,.044,.014,fabric,HIDE,.113,s*.161,s*.123);
   buckle(g,[x,h+.014,-.204],.018,s*.1)
  }
 }
 const waist=(u,t)=>[.22*sin(u*TAU),.121-.089*t+.043*sin(u*TAU+.4),.188*cos(u*TAU)];
 loft(g,waist,hideB,HIDE,63,6);
 for(let t of [.061,.91])fillet(g,u=>waist(u,t),.00289,gold,HIDE,57);
 buckle(g,[.008,.073,-.198],.043,.16);
 for(let j=0;j<23;j++)rivet(g,waist(j/23,.43),.0041);
 if(i!==2){
  const sash=(u,v)=>[.15-.326*v+(u-.5)*.059,.529-.472*v+(u-.5)*.029,-.178-.043*sin(PI*v)+.031*abs(2*v-1)];
  loft(g,sash,i===5?0x847268:leatherA,HIDE,9,38);
  for(let v of [.03,.959])fillet(g,t=>sash(v,t),.0028,gold,HIDE,34);
  buckle(g,sash(.51,.416),.027,.485)
 }else{
  for(let j=0;j<4;j++){
   fillet(g,t=>[(t-.5)*.224,.484-.026*j-(.082+.004*j)*sin(t*PI),-.152-.051*sin(PI*t)-.002*j],.0025,gold,PLATE,23);
   rivet(g,[.111,.484-.026*j,-.15],.0064,gold)
  }
 }
 if(i===4){
  shape(g,0,.269,.244,.224,.294,.114,0x635039,HIDE,0,0,0,4);
  part(g,cube(),0,.265,.318,.324,.33,.061,0x684837,HIDE);
  wrapPart(g,0,.476,.233,.077,.52,.077,0x7c6e55,QUILT,1,0,PI/2);
  for(let s of [-1,1]){
   let x=s*.113;
   part(g,hoop(.081,32),x,.477,.232,.08,.08,.08,hideB,HIDE,0,PI/2);
   part(g,cube(),x,.237,.355,.034,.361,.012,hideB,HIDE);
   buckle(g,[x,.227,.366],.026,0);
   shape(g,s*.195,.137,.187,.068,.117,.074,0x654532,HIDE,0,0,s*.15,3)
  }
 }
 if(i===1||i===3){
  for(let j=0;j<(i===3?1:3);j++){
   const x=i===3?.203:.128+.033*j,z=i===3?-.13:-.171+.048*j,r=i===3?.058:.027;
   let u=joint(g,x,i===1?-.047:-.097,z);
   wrapPart(u,0,0,0,r,.165,r,glow,'gem',1);
   wrapPart(u,0,0,0,r*.44,.139,r*.47,glow,'lit',1);
   for(let s of [-1,1])wrapPart(u,0,.081*s,0,r*1.14,.026,r*1.14,gold,PLATE,.95);
   for(let k=0;k<7;k++)strip(u,[r*cos(k*.898),-.082,r*sin(k*.898)],[r*cos(k*.898),.081,r*sin(k*.898)],.004,brassB,PLATE,1)
  }
  if(i===1){
   part(g,cube(),-.127,.336,-.172,.066,.087,.012,0xcdc8b4,QUILT,.11,.23,-.12);
   for(let j=0;j<4;j++)part(g,cube(),-.131,.316+.011*j,-.181,.051,.004,.005,0x2b3540,HIDE,0,0,-.12)
  }
 }
 return i===2||i===5?halfMantle(g,i===2):null
}
function sleeveArt(arm,elbow,hand,s,i){
 let [,,,,,cloth,gold,base]=origins[i];
 const upper=(u,v)=>{
  let a=u*TAU,r=.085+.006*sin(a*9+v*2)+.008*sin(v*4*PI+a)+.006*cos(v*27+a*4);
  return [(r+.004)*sin(a)+s*.009,.065-v*.387+.027*cos(a*2+.28)*v,r*cos(a)]
 };
 loft(arm,upper,i===5?base:cloth,QUILT,46,29);
 for(let k=0;k<3;k++)fillet(arm,t=>upper(t,.86+.047*k),k===1?.00642:.0031,k===1?base:gold,k===1?HIDE:PLATE,43);
 if(i===2||i===3||i===1&&s<0){
  for(let j=0;j<(i===1?1:3);j++){
   const lame=(u,v)=>{
    let a=(u-.5)*4.34,r=.105+.014*j+.018*sin(PI*v);
    return [s*(.012+r*(.53+.48*v)*cos(a)),.042+.034*j-.086*v+.035*cos(a*2.08),r*(.75+.31*v)*sin(a)]
   };
   loft(arm,lame,i===3?0x565152:0x645b5d,PLATE,32,12);
   fillet(arm,t=>lame(t,.986),.004,gold,PLATE,34);
   if(j===2){sprig(arm,lame,.54);gemMount(arm,lame,.5,.39,origins[i][8],.0136)}
  }
 }
 const fore=(u,v)=>{
  let a=TAU*u,r=.077-.025*v+.005*sin(a*8+v*6.27)+.004*cos(v*29+a*2);
  return [r*sin(a),-.011-v*.257+.007*sin(a*3),r*cos(a)]
 };
 loft(elbow,fore,i===1?cloth:base,QUILT,35,22);
 for(let j=0;j<(i===5?6:3);j++){
  const v=.799-j*(i===5?.13:.191);
  let belt=(u,t)=>fore(u,v+t*.111+.028*sin(u*TAU+j)).map((q,j)=>j===1?q:q*1.061);
  loft(elbow,belt,i===5?0x90816d:leatherA,HIDE,31,5);
  fillet(elbow,t=>belt(t,1),.0023,gold,HIDE,29);
  if(i!==5)rivet(elbow,belt(.21*s,.5),.0053)
 }
 if(i!==5)for(let j=0;j<4;j++)shape(hand,s*.033,-.052,-.034+j*.022,.014,.044,.012,brassB,PLATE,0,0,s*.09,2)
}
function trouserArt(hip,s,i){
 let [,,,,,cloth,gold,base]=origins[i];
 const field=(u,v)=>{
  let a=u*TAU,r=.106-.019*v+.004*sin(a*6+v*4)+.006*cos(v*31+4*sin(a*2))+.008*sin(PI*v);
  return [r*cos(a)*s,-.436*v+.013*sin(a+v*3.42),r*1.154*sin(a)+.014]
 };
 loft(hip,field,base,QUILT,46,33);
 for(let a of [.05,.08,.34])fillet(hip,t=>field(a,t),.0029,cloth,HIDE,23);
 for(let j of [.43,.677,.91]){
  let slot=(a,v)=>field(a,j+v*.065+.036*sin(6.28*a)).map((q,k)=>k===1?q:q*1.068);
  loft(hip,slot,i===5?cloth:hideB,HIDE,47,4);
  if(i!==5)buckle(hip,slot(.927,.55),.017,s*.21)
 }
 if(i!==5){
  let guard=(u,v)=>[s*(.122+.016*sin(PI*u)),.021-.315*v+.051*(u-.38),.25*(u-.5)+.034];
  loft(hip,guard,i===3?steelA:cloth,i===3?PLATE:QUILT,21,17);
  for(let v of [.051,.965])fillet(hip,t=>guard(t,v),.003,gold,HIDE,18);
  for(let j of [.113,.821])fillet(hip,t=>guard(j,t),.0025,gold,HIDE,19)
 }
}
function bootArt(knee,s,i){
 let [,,,,,cloth,gold,base]=origins[i];
 const leather=i===1?0x494447:i===3?0x43322c:i===5?0x796856:0x4c3932;
 const end=i===3?.031:i===5?.097:.128;
 const outer=(u,v)=>{
  let a=u*TAU,r=.084-.018*v+.007*cos(v*22+a*2)+.005*sin(a*6);
  return [r*cos(a),-end-v*(.426-end)+.008*sin(a),.012+1.122*r*sin(a)]
 };
 loft(knee,outer,leather,HIDE,38,27);
 for(let j=0;j<7;j++){
  let f=j*.134,p=t=>outer(t,f+.047*sin(t*TAU+.51*j));
  fillet(knee,p,j===0?.009:.005,i===5?cloth:j%2?hideB:brassB,HIDE,39);
  if(j%3===0&&i!==5)buckle(knee,p(.902*s),.017,s*.06)
 }
}


// ---- 18-dermis.js ----
// Local pigment sampled from the supplied painted guide. It is tied to the
// facial surface and is lit by the same sun and emissive lamps as the body.
const dermisVS=`
attribute vec2 pigmentUv,oppositeUv;
attribute vec3 closePose;
attribute vec2 finishInfo;
uniform float uTime;
varying vec3 P,N,Q;
varying vec2 A,B,uvFace,mask;
varying float pulse;
void main(){
 float tick=mod(uTime+1.31,6.83);
 float wink=(1.-smoothstep(.017,.105,abs(tick-.777)))+
            (1.-smoothstep(.017,.084,abs(tick-5.49)));
 pulse=wink;
 vec3 p=position+closePose*wink;
 Q=position*1000.;
 P=(modelMatrix*vec4(p,1.)).xyz;N=normalize(transpose(mat3(viewMatrix))*normalMatrix*normal);
 A=pigmentUv;B=oppositeUv;uvFace=uv;mask=finishInfo;
 gl_Position=projectionMatrix*viewMatrix*vec4(P,1.);
}`;
const dermisFS=shaderHead+shadowGL+`
varying vec3 P,N,Q;
varying vec2 A,B,uvFace,mask;
varying float pulse;
uniform sampler2D pigment,storm;
uniform vec4 persona;
uniform vec4 emitters[10];uniform vec3 radiance[10];
float softSpot(vec2 p,vec2 c,vec2 s){vec2 a=(p-c)/s;return exp(-dot(a,a));}
float luma(vec3 c){return dot(c,vec3(.279,.58,.141));}
vec3 inks(vec2 uv){
 vec2 t=vec2(.0026,.00219);
 vec3 v=texture2D(pigment,uv).rgb;
 vec3 blur=(texture2D(pigment,uv+vec2(t.x,0.)).rgb+texture2D(pigment,uv-vec2(t.x,0.)).rgb+
  texture2D(pigment,uv+vec2(0.,t.y)).rgb+texture2D(pigment,uv-vec2(0.,t.y)).rgb)*.25;
 return max(vec3(.009),v+(v-blur)*.34);
}
void main(){
 vec3 eye=cameraPosition-P;float d=length(eye);vec3 V=eye/d;
 vec3 normal=normalize(N);if(dot(normal,V)<0.)normal=-normal;
 vec3 viewN=normalize(mat3(viewMatrix)*normal);
 int k=int(mask.x+.1);float a=abs(Q.x);
 vec2 local=vec2(Q.x+Q.z*.648,Q.y+Q.z*.224);
 vec2 st=Q.xy;
 vec3 L=normalize(sunlight);float nl=dot(normal,L);
 float shade=uBasement<.5?shadowAt(P,normal,d,max(0.,nl)):0.;
 float sunlightAt=smoothstep(-.31,1.,nl)*shade;
 float micro=noise(local*3.17)-.5,pore=noise(local*1.241)-.5;
 float detail=1.-smoothstep(.67,3.6,d);
 float flesh=mask.y;
 vec3 color=vec3(.39,.267,.219);
 float shine=.137,exponent=47.;
 if(k==0||k==1||k==3){
  vec3 orig=inks(A),opposite=inks(B);
  float shadowSide=smoothstep(-3.,52.,Q.x);
  float outer=smoothstep(45.,73.,a);
  float farCheek=smoothstep(22.,47.,Q.x)*smoothstep(25.,46.,-Q.z);
  farCheek=max(farCheek,smoothstep(17.,34.,Q.x)*smoothstep(56.,83.,-Q.y));
  float lower=smoothstep(80.,108.,-Q.y);
  float mouth=softSpot(st,vec2(0.,-66.),vec2(24.,7.57));
  float orbit=softSpot(vec2(a,Q.y),vec2(31.,.5),vec2(22.,14.));
  float eyelash=softSpot(vec2(a,Q.y),vec2(31.,1.),vec2(16.,6.));
  // Recover detail on the shaded side without reflecting the painted scar.
  vec3 reference=orig*(1.+shadowSide*(.362-.11*outer));
  vec3 remap=mix(vec3(luma(opposite)),opposite,.856);
  float scar=softSpot(vec2(a,Q.y),vec2(51.,-29.),vec2(15.,14.));
  remap=mix(remap,vec3(luma(opposite)*1.15,luma(opposite)*.962,luma(opposite)*.81),scar*.83);
  reference=mix(reference,remap*.92,(1.-.27*scar)*farCheek);
  float rough=fbm(local*.578)*.571+.429*fbm(vec2(Q.z*.67+Q.x*.13,Q.y*.59));
  vec3 tint=vec3(.426,.315,.268)*(.861+.237*rough+.047*pore);
  tint*=1.-lower*.173-smoothstep(43.,66.,Q.y)*.276;
  float temple=smoothstep(51.,68.,a)*(.64+.34*smoothstep(-36.,-4.,Q.y));
  // Avoid re-projecting painted locks and the old silhouette onto the side plane.
  float sideburn=smoothstep(42.7,57.8,a)*smoothstep(-42.,-11.,Q.y);
  temple=max(temple,.91*sideburn);
  float sideOcclusion=smoothstep(55.,72.,a)*(1.-smoothstep(-73.,-43.,Q.y))*smoothstep(9.,67.,-Q.z);
  tint*=1.-sideOcclusion*.078;
  float amount=clamp(flesh-temple,0.,1.)*smoothstep(32.,66.,-Q.z);
  // Break up the mirrored stroke on the clear cheek. The incision belongs only to one side.
  float untouched=softSpot(st,vec2(47.1,-29.),vec2(17.4,20.35));
  amount*=1.-.66*untouched;
  color=mix(tint,reference,amount);
  float flush=softSpot(vec2(a,Q.y),vec2(44.1,-23.7),vec2(19.71,13.41));
  color+=vec3(.018,-.004,-.002)*flush;
  float stray=smoothstep(41.,64.,a)*smoothstep(-52.,-18.,Q.y);
  color*=1.-.096*stray;
  color=mix(color,vec3(luma(color)*1.12,luma(color)*.927,luma(color)*.84),.122);
  color*=1.011+.068*micro*detail+.061*pore*detail;
  float jaw=(1.-persona.x)*smoothstep(51.,96.,-Q.y)*smoothstep(.72,.97,noise(local*2.67))*(1.-mouth);
  color*=1.-.188*jaw*detail;
  if(persona.x>.1){
   vec3 even=mix(vec3(.416,.303,.269),vec3(.572,.428,.366),clamp(.19+.71*noise(local*.086),0.,1.));
   float blend=clamp(.493-.274*orbit-.432*mouth-.27*softSpot(st,vec2(0.,-29.),vec2(19.,18.)),.08,.643);
   color=mix(color,even,blend*flesh);color+=vec3(.045,.006,.013)*mouth;
   color+=vec3(.044,.009,.018)*softSpot(vec2(a,Q.y),vec2(46.,-27.),vec2(18.,14.));
  }
  // Soft brow root and temple shadow under the fringe.
  float browT=clamp((a-11.4)/39.,.0,1.);
  float browY=mix(13.24,15.15,persona.x)+5.35*browT+3.41*sin(3.14159265*browT)-4.079*pow(browT,3.)+.54*sign(Q.x);
  float baseBrow=softSpot(vec2(a,Q.y),vec2(30.,browY),vec2(18.8,3.18-.78*persona.x));
  color=mix(color,vec3(.101,.076,.078),baseBrow*(.697+.163*persona.x+.273*pore));
  float fringe=53.-.0049*Q.x*Q.x+1.7*sin(Q.x*.31);
  color*=1.-.261*smoothstep(fringe-15.,fringe+9.,Q.y);
  color*=1.-.138*(1.-persona.x)*smoothstep(36.,66.,a)*smoothstep(12.,42.,Q.y);
  float age=persona.y;
  float wrinkle=softSpot(vec2(a,Q.y),vec2(48.,-4.),vec2(11.,7.));
  color*=1.-.2*age*wrinkle*pow(.5+.5*cos(Q.y*2.32+.55*a+.68*rough),4.);
  color=mix(color,vec3(.407,.362,.327),age*smoothstep(56.,94.,-Q.y)*(1.-mouth)*.37);
  float bridge=softSpot(st,vec2(1.,-19.),vec2(11.,22.));
  float sweat=softSpot(st,vec2(2.,31.),vec2(49.,26.))+softSpot(vec2(a,Q.y),vec2(43.,-21.),vec2(15.,19.));
  shine=.042+.076*bridge+.037*sweat+.063*mouth;
  shine*=.761+.71*rough+.314*pore;
  color*=1.+.044*orbit;
  // The advancing lid hides the underlying sclera.
  color=mix(color,vec3(.297,.194,.163)*(1.+.15*pore),eyelash*pulse*.876);
  if(k==1){
   color=mix(color,vec3(.428,.289,.257)*(.751+.22*uvFace.y+.217*rough),.396);
   float top=step(.04,Q.y-.113*(a-31.));
   float fold=softSpot(vec2(a,uvFace.y),vec2(30.,.476),vec2(14.91,.091));
   float lashRoot=exp(-uvFace.y*16.7);
   color*=.881+.126*smoothstep(.0,.69,uvFace.y)-.21*fold*top;
   color=mix(color,vec3(.092,.056,.053),lashRoot*(.71*top+.18));
   color+=vec3(.039,.024,.013)*fold*(1.-top);shine=.047;
  }
  if(k==3){color=mix(color,vec3(.384,.222,.209)*(.98+.13*pore),.21);shine=.057;}
 }else if(k==2){
  float u=uvFace.x,v=uvFace.y;
  float glance=.231*sin(1.76*uTime)+.35*tanh(5.1*sin(.93*uTime+.45));
  vec2 q=vec2(a-mix(30.01,29.37,persona.x)+(.147+glance)*sign(Q.x),Q.y-.813-.097*sin(1.163*uTime));
  float r=length(q),ang=atan(q.y,q.x);
  float radial=noise(vec2(ang*41.,r*.65));
  radial=.811*radial+.189*noise(vec2(ang*75.,r*.482));
  vec3 white=mix(vec3(.264,.139,.119),vec3(.528,.453,.428),smoothstep(.035,.351,min(u,1.-u)));
  white*=.941+.031*pore+.059*pow(1.-abs(2.*v-1.),2.);
  float vein=noise(vec2(ang*14.+1.17,r*2.8));
  vec3 iris=mix(vec3(.071,.045,.041),vec3(.315,.184,.109),radial*.627);
  iris*=.82+vein*.36;
  iris*=.61+.59*smoothstep(.0,5.23,r);
  iris=mix(iris,vec3(.023,.018,.02),1.-smoothstep(2.98,3.35,r));
  iris*=1.-.4*smoothstep(4.96,5.825,r);
  color=mix(iris,white,smoothstep(5.81,6.405,r))*(.501+.384*pow(max(0.,sin(3.14159*v)),.44));
  color*=.539+.504*smoothstep(.037,.635,v);
  color*=1.-.49*(1.-smoothstep(.0,.19,v));
  float meniscus=softSpot(vec2(u,v),vec2(.091,.66),vec2(.081,.318));
  color+=vec3(.065,.001,.002)*meniscus;
  color+=vec3(.114,.081,.069)*softSpot(vec2(u,v),vec2(.119,.7),vec2(.018,.116));
  float waterline=smoothstep(.84,.991,v)*pow(max(.0,sin(3.14159*u)),.68);
  color+=vec3(.098,.074,.061)*waterline;
  shine=.111+.27*waterline;exponent=148.;
  float glint=softSpot(q,vec2(sign(Q.x)*2.41,2.31),vec2(.636,.417));
  color+=glint*vec3(1.,.962,.822);
  float skyLine=softSpot(q,vec2(sign(Q.x)*1.85,1.52),vec2(2.064,.621));
  color+=vec3(.127,.132,.146)*skyLine;
  color+=.071*softSpot(q,vec2(-1.261,-2.31),vec2(3.12,1.63));
  color+=vec3(.337,.336,.299)*softSpot(q,vec2(-sign(Q.x)*3.12,1.244),vec2(.277,.362));
  color*=1.-.911*smoothstep(.39,.99,pulse);
 }else if(k==4){
  float dist=length((uvFace-.5)*vec2(1.,.63));
  color=mix(vec3(.044,.021,.022),vec3(.253,.11,.081),smoothstep(.11,.39,dist));shine=.026;
 }else if(k==5){
  float concha=softSpot(Q.zy,vec2(-5.,-21.),vec2(5.14,6.14));
  float shadeLine=softSpot(Q.zy,vec2(-7.33,-21.22),vec2(2.39,3.17));
  float innerRim=softSpot(Q.zy,vec2(2.31,-16.8),vec2(2.94,10.37));
  float recess=exp(-pow(abs(uvFace.y-.67)*10.8,2.))*smoothstep(-32.,-8.,Q.y)*smoothstep(-9.,4.,Q.z);
  float lobe=softSpot(Q.zy,vec2(-6.,-36.),vec2(8.2,10.3));
  float rim=smoothstep(.64,.856,uvFace.y)*(1.-smoothstep(.881,1.,uvFace.y));
  color=vec3(.439,.307,.264)*(.863+.134*noise(Q.zy*.36)+.038*micro);
  color=mix(color,vec3(.434,.246,.21),.34*concha+.23*rim+.26*lobe);
  color*=.613+.52*clamp(mask.y,.11,.911);
  color*=1.-.19*concha-.241*shadeLine-.127*recess;
  color*=.993+.036*noise(Q.zy*1.562)+.041*pore;
  color+=vec3(.028,.022,.017)*rim+vec3(.021,.017,.011)*innerRim;
  color=mix(color,vec3(.411,.322,.284),.12+.146*lobe);
  shine=.036+.022*rim+.017*innerRim;
 }else if(k==6){
  float angle=uvFace.x*6.283185,up=uvFace.y;
  float band=abs(cos(angle+.32*(up-.5)));
  float shade=.386+.47*smoothstep(.0,.39,up)*(1.-smoothstep(.24,.68,up));
  shade*=.89+.16*band+.12*noise(Q.xy*.31)+.072*micro;
  color=vec3(.428,.306,.259)*shade;
  color*=.982+.053*noise(vec2(Q.x*.048,Q.y*.091+Q.z*.033));
  shine=.026;
 }
 if(k==0){
  float scalp=max(smoothstep(67.,81.,Q.y),smoothstep(15.,35.,Q.z)*smoothstep(-66.,-18.,Q.y));
  color=mix(color,vec3(.13,.094,.092)*(.82+.46*pore),scalp*.953);
 }
 color*=vec3(.825+.255*persona.z,.815+.247*persona.z,.817+.228*persona.z);
 vec3 studioL=normalize(vec3(-.53,.81,.661));
 float key=max(.0,dot(viewN,studioL));
 float rim=smoothstep(.49,1.,1.-abs(dot(V,normal)));
 vec3 H=normalize(normalize((mat3(viewMatrix))*V)+studioL);
 float softSpec=pow(max(.0,dot(H,viewN)),exponent)*shine;
 float sunSpec=pow(max(.0,dot(normalize(V+L),normal)),exponent)*shade*shine;
 float look=clamp(dot(V,normal),0.,1.);
 vec3 light=mix(vec3(.71,.736,.803),vec3(.852,.84,.817),clamp(normal.y+.42,0.,1.));
 light+=vec3(.239,.238,.221)*key+vec3(.121,.116,.093)*look;
 light+=dayLight*sunlightAt*.346;
 light=mix(light,light*vec3(.744,.792,.872),uNight);
 if(uBasement>.5)light*=vec3(.734,.786,.752);
 vec3 col=color*light+vec3(.98,.867,.733)*(softSpec+sunSpec*.584)+rim*vec3(.036,.031,.043);
 for(int j=0;j<10;j++){
  vec3 diff=emitters[j].xyz-P;float v=dot(diff,diff)+.812;
  float w=max(.0,1.-v/(emitters[j].w*emitters[j].w+.1));
  col+=radiance[j]*color*max(.047,dot(normal,normalize(diff)))*(.618*w*w/v);
 }
 gl_FragColor=vec4(fogged(col,P,d),1.);
}`;
let faceSurface;
function faceMaterial(){
 faceSurface??=new T.ShaderMaterial({uniforms:U,vertexShader:dermisVS,fragmentShader:dermisFS,side:T.DoubleSide});
 return faceSurface
}
function dermalMesh(head,verts,indices,tex,uv0,uv1,morph,kinds){
 const g=polygonGeo(verts,indices,tex);
 for(let [id,data,n] of [['pigmentUv',uv0,2],['oppositeUv',uv1,2],['closePose',morph,3],['finishInfo',kinds,2]])g.setAttribute(id,new T.Float32BufferAttribute(data,n));
 const o=new T.Mesh(g,faceMaterial());
 o.userData.movable=true;o.name='颜面 · 连续皮肤与眼睑';head.add(o);return o
}


// ---- 18-fidelity.js ----
// Character detail is selected only for rendering. Both index buffers address
// the very same morphed vertices. No second rig, altered collision or animation.
function dressIndices(mesh,coarse){
 const g=mesh.geometry;
 if(!g.index||!coarse.length||coarse.length>=g.index.count*.89)return;
 const a=g.index.array instanceof Uint32Array?T.Uint32BufferAttribute:T.Uint16BufferAttribute;
 g.userData.sculpt=g.index;g.userData.travel=new a(coarse,1)
}
function sheetLod(arr,off,w,h,step){
 const at=(i,j)=>off+j*(w+1)+i;
 for(let j=0;j<h;j+=step)for(let i=0;i<w;i+=step){
  const l=min(i+step,w),r=min(j+step,h);
  arr.push(at(i,j),at(l,j),at(l,r),at(i,j),at(l,r),at(i,r))
 }
}
function strandLod(geo,n,k,small){
 const reduced=[];
 if(!small){
  const v=[];for(let j=0;j<k;j+=k>5?2:1)v.push(j);
  for(let i=0;i<n;i+=2){
   const a=i*k,b=min(n,i+2)*k;
   for(let j=0;j<v.length;j++){
    const u=v[j],t=v[(j+1)%v.length];
    reduced.push(a+u,a+t,b+t,a+u,b+t,b+u)
   }
  }
 }
 geo.userData.strands=reduced
}
function renderFace(a,close=false){
 if(!a?.faces)return;
 const shape=a.faces[a.sex];
 if(!shape)return;
 const d=close?0:cam.position.distanceTo(a.g.position.clone().addScaledVector(up,1.617));
 const high=close||d<([1.31,2.11,2.72][detail]+(shape.high?.27:0));
 if(shape.high===high)return;
 shape.high=high;
 for(const x of shape.meshes){
  const g=x.geometry;
  if(g.userData.sculpt)g.setIndex(high?g.userData.sculpt:g.userData.travel)
 }
}


// ---- 18-footwear.js ----
// The last runs heel to toe. Height is measured from the ankle pivot.
// Crown profile and welt follow different sections to keep the toes broad
// while the heel and instep are much narrower.
function lastedBoot(g,s,n){
 const empty=n<0;
 const token=empty?0x5c4940:origins[n][6];
 const outer=empty?0x291f21:[0x3c2e2c,0x454047,0x4c3232,0x3b302d,0x573d2c,0x534739][n];
 const dark=0x231e21,welt=n===5?0x59463a:0x533a2d;
 const rows=[
  [.084,.0,-.053,-.066],[.082,.033,-.018,-.082],[.067,.054,.022,-.089],
  [.036,.064,.037,-.09],[-.029,.065,.055,-.078],[-.082,.069,.017,-.087],
  [-.119,.074,-.022,-.097],[-.157,.076,-.037,-.099],[-.191,.066,-.048,-.095],
  [-.213,.038,-.052,-.089],[-.219,.0,-.071,-.077]
 ];
 function section(t){
  const u=clamp(t)*10,i=min(9,floor(u)),f=u-i;
  const a=rows[max(0,i-1)],b=rows[i],c=rows[i+1],d=rows[min(10,i+2)];
  const column=j=>b[j]+f*.5*(c[j]-a[j]+f*(2*a[j]-5*b[j]+4*c[j]-d[j]+f*(3*(b[j]-c[j])+d[j]-a[j])));
  return [column(0),column(1),column(2),column(3)]
 }
 const pow2=(a,k)=>Math.sign(a)*pow(abs(a),k);
 const offset=t=>.01*s*(smooth((t-.28)/.44)-1.47*smooth((t-.68)/.34));
 const size=empty?.82:n===3?1.036:n===5?.931:1;
 const last=(u,t)=>{
  const [z,w,high,low]=section(t),a=TAU*u;
  return [offset(t)+size*w*pow2(sin(a),.84),.5*(high+low+(high-low)*pow2(cos(a),.76)),z]
 };
 const outsole=(u,t)=>{
  const [z,w,high,low]=section(t);
  return [offset(t)+(size+.073)*w*(u-.5)*2,low-.011,z]
 };
 loft(g,last,outer,HIDE,empty?15:32,empty?18:40);
 const layer=(a,b,y0,y1,c)=>{
  const pos=[],index=[],steps=empty?14:33;
  for(let i=0;i<=steps;i++){
   const t=mix(a,b,i/steps);
   for(let [u,edge,h] of [[0,0,y0],[1,0,y0],[1,1,y1],[0,1,y1]]){
    let [x,y,z]=outsole(u,t);x*=1-edge*.026;
    y=typeof h==='function'?h(t,y):h;
    pos.push(x,y,z)
   }
   if(i)for(let j=0;j<4;j++){
    const p=(i-1)*4+j,q=(i-1)*4+(j+1)%4;
    index.push(p,q,p+4,q,q+4,p+4)
   }
  }
  let e=steps*4;
  index.push(0,1,2,0,2,3,e,e+2,e+1,e,e+3,e+2);
  solid(polygonGeo(pos,index),c,HIDE,g)
 };
 const bridge=(t,y)=>-.111+.022*exp(-((t-.41)**2)/.008)+.014*smooth((t-.79)/.2);
 layer(0,1,(t,y)=>y+.021,bridge,welt);
 layer(.0,.386,bridge,-.129,dark);
 layer(.46,1,bridge,t=>-.128+.022*smooth((t-.73)/.27),dark);
 if(empty)return;
 const seam=(u,t,h)=>{const a=outsole(u,t);a[1]+=h;return a};
 for(let u of [0,1]){
  fillet(g,t=>seam(u,t,.011),.0037,token,n===5?HIDE:PLATE,46);
  fillet(g,t=>seam(u,t,.003),.0025,0x372a24,HIDE,46);
  for(let i=0;i<15;i++){
   let t=(i+.62)/15;
   fillet(g,q=>seam(u,t+.031*q,.0115),.00189,0x967762,HIDE,2,4)
  }
 }
 for(let t of [.13,.245,.514,.59,.66,.74,.826]){
  const [z,w]=section(t);
  for(const j of [-1,1])part(g,cube(),offset(t)+w*j*.423,-.128+.021*smooth((t-.73)/.27),z,w*.838,.0068,.016,0x282227,HIDE,0,j*.223)
 }
 const armored=n===0||n===3,polished=n===2;
 function arch(u,t,puff){
  const [z,w,top,low]=section(t),x=u*2-1;
  const dome=pow(max(0.,1.-x*x),.42);
  return [offset(t)+(size+puff)*w*x,low+.006+(top-low+.0055)*dome+puff*.006,z]
 }
 if(armored||polished){
  // Hinged, overlapping plates. Each relief follows the true section of
  // the foot and ends on the narrow side piping.
  let lim=n===0?4:3;
  for(let j=0;j<lim;j++){
   const f=(u,v)=>{
    const a=abs(2*u-1),l=j/(lim-1);
    let t=mix(.392,.751,l)+v*(j===lim-1?.239:.57/lim)+(.029+.014*v)*(1-a)*(1-l);
    const q=arch(u,min(t,.9999),.066+.021*(1-v));
    q[1]+=.012*(1-a)*(.81+.19*sin(u*PI))*(1-l*.54)+.006*sin(PI*v);
    q[2]-=.0041*v;return q
   };
   loft(g,f,j%2?steelA:n===3?0x574338:steelB,PLATE,34,11);
   fillet(g,u=>f(u,1),.0032,token,PLATE,30,6);
   fillet(g,u=>f(u,.882),.0013,0x383439,PLATE,29);
   fillet(g,v=>f(.5,v),.0017,j%2?brassB:token,PLATE,10);
   for(let m of [.072,.928])rivet(g,f(m,.714),.0047,token);
   if(j===lim-1&&n===0)for(let u of [-1,1])for(let k of [0,1])
    fillet(g,t=>f(.5+u*.33*t,.74-.48*t-.215*k),.00162,token,PLATE,15,5)
  }
 }else{
  const accent=n===1?0xaaa495:n===4?0xbba785:0x947760;
  for(let j=0;j<6;j++){
   let a=.347+.056*j;
   for(let x of [-1,1]){
    let f=t=>arch(.5+x*(.299-.598*t),a+.068*t,.071);
    fillet(g,f,.00283,accent,HIDE,13,5);
    rivet(g,f(0),.0045,n===5?hideB:token)
   }
  }
  const cap=(u,v)=>arch(u,mix(.694,.992,v),.064);
  loft(g,cap,tint(outer,.81),HIDE,24,12);
  fillet(g,t=>cap(t,.012),.0031,accent,HIDE,22)
 }
 const back=(u,v)=>{
  const a=(u-.5)*PI*1.12;
  return [.069*sin(a),-.092+(.093+.018*cos(a))*v,.016+.069*cos(a)]
 };
 loft(g,back,armored?steelB:tint(outer,.92),armored?PLATE:HIDE,26,9);
 fillet(g,t=>back(t,.99),.0031,token,armored?PLATE:HIDE,25);
 for(let u of [.14,.5,.86])rivet(g,back(u,.818),.0043,n===5?hideB:token)
}


// ---- 18-goldsmith.js ----
// Original articulated pilgrim, sculpted in local metres. No imported model required.
const steelA=0x59575b,steelB=0x43434a,brassA=0xb39366,brassB=0x816043,silverA=0xcbbdaa,leatherA=0x593c31,hideB=0x392e30;
const PLATE=17,HIDE=18,MAIL=19,QUILT=20,HAIR=21,SKIN=22,CAPE=23,IVORY_EYE=24;
function loft(g,f,c,m=PLATE,w=18,h=7,cut=null){
 const p=[],ix=[],uv=[];
 for(let j=0;j<=h;j++)for(let i=0;i<=w;i++){
  const a=i/w,b=j/h,k=j*(w+1)+i;
  p.push(...f(a,b));uv.push(a,b);
  if(i&&j&&(!cut||!cut(a,b,i,j)))ix.push(k-w-2,k-w-1,k,k-w-2,k,k-1)
 }
 return solid(polygonGeo(p,ix,uv),c,m,g)
}
// Parallel-transport frame, tapered elliptical cross section. Used for hair,
// embossed wirework, hems, bindings and the fine roots on the keeper's mask.
function fillet(g,fn,r,c=brassA,m=PLATE,n=16,sides=5,flat=1){
 const pts=[],v=[],ix=[],uv=[];
 for(let i=0;i<=n;i++)pts.push(V(...fn(i/n)));
 let normal=null;
 for(let i=0;i<=n;i++){
  let t=i/n,p=pts[i],D=pts[min(n,i+1)].clone().sub(pts[max(0,i-1)]).normalize();
  if(!normal)normal=abs(D.y)>.93?X.clone():up.clone();
  normal.addScaledVector(D,-normal.dot(D)).normalize();
  let b=V().crossVectors(D,normal),d=typeof r==='function'?r(t):r;
  for(let j=0;j<sides;j++){
   let a=j*TAU/sides,pt=p.clone().addScaledVector(normal,d*cos(a)*flat).addScaledVector(b,d*sin(a));
   let k=i*sides+j,l=i*sides+(j+1)%sides;v.push(pt.x,pt.y,pt.z);uv.push(t,j/sides);
   if(i)ix.push(k-sides,l-sides,l,k-sides,l,k)
  }
 }
 const mesh=solid(polygonGeo(v,ix,uv),c,m,g);
 if(m===HAIR&&g.name==='发束'){
  const along=new Float32Array(4*(n+1)*sides);
  const seed=pts[0].x*173.+pts[0].z*47.;
  for(let i=0;i<=n;i++){
   const D=pts[min(n,i+1)].clone().sub(pts[max(i-1,0)]).normalize();
   for(let j=0;j<sides;j++){
    const l=(i*sides+j)*4;
    along[l]=D.x;along[l+1]=D.y;along[l+2]=D.z;
    along[l+3]=seed+sin(TAU*j/sides+.615)*.417
   }
  }
  mesh.geometry.userData.fibers=along;
  strandLod(mesh.geometry,n,sides,sides<5)
 }
 return mesh
}
function lace(g,pts,r,c=brassA,m=PLATE,n=14,side=6,flat=1){
 const curve=new T.CatmullRomCurve3(pts.map(x=>V(...x)));
 return fillet(g,t=>curve.getPoint(t).toArray(),r,c,m,n,side,flat)
}
function rivet(g,p,r=.0057,c=brassA){
 return shape(g,...p,r,r,r,c,PLATE,0,0,0,1)
}
function quartzTip(g,A,B,r,c){
 let d=V(...B).sub(V(...A));
 const geo=G('jewel5',()=>{const g=profile([[0,.46,.49],[.15,.91,.88],[.67,1,.81],[.9,.34,.56],[1,0,0]],5).toNonIndexed();g.computeVertexNormals();return g});
 const obj=part(g,geo,...A,r,d.length(),r,c,'gem');
 obj.quaternion.setFromUnitVectors(up,d.normalize())
}
function sprig(g,patch,size=1){
 // The college ginkgo motif is repeated at the throat, coat hem and breast.
 const gold=(x,y,X,Y,r)=>fillet(g,t=>patch(mix(x,X,t),mix(y,Y,t)+.017*sin(t*PI)),t=>r*(1.14-.62*t)*size,brassA,PLATE,10);
 gold(.5,.998,.5,.04,.0053);
 for(let i=0;i<3;i++)for(let s of [-1,1]){
  const v=.37+i*.272;
  gold(.5,v,.5+s*.089,v-.157,.0034);
  gold(.5+s*.089,v-.157,.5+s*.232,v-.257,.0033);
  gold(.5+s*.089,v-.157,.5+s*.11,v-.31,.0021);
  gold(.5+s*.145,v-.203,.5+s*.18,v-.21,.0019);
  rivet(g,patch(.5+s*.232,v-.257),.0047*size,silverA)
 }
}
function gemMount(g,patch,u,v,c,sz){
 const p=patch(u,v);rivet(g,p,sz,brassB);
 shape(g,...p,sz*.73,sz*1.23,sz*1.075,c,'gem',0,0,0,1);
 for(let j=0;j<8;j++)rivet(g,patch(u+.043*cos(j*.7854),v+.075*sin(j*.7854)),.0032,silverA)
}
function buckle(g,pos,s,ang=0){
 const root=joint(g,...pos);root.rotation.y=ang;
 const curve=a=>[s*Math.sign(sin(a))*pow(abs(sin(a)),.42),s*.79*Math.sign(cos(a))*pow(abs(cos(a)),.48),0];
 fillet(root,t=>curve(t*TAU),s*.115,brassA,PLATE,42,8);
 strip(root,[0,-s*.74,s*.09],[s*.16,s*.32,s*.14],s*.082,brassA,PLATE)
}
function regalia(g,h,boss,hair){
 // Layered wraps, bias seams and a riveted high gorget. One continuous
 // surface for each fold keeps the colour and weave attached while bending.
 for(let k=0;k<4;k++){
  const slope=k/3;
  const stole=(u,v)=>{
   const a=u*TAU,w=slope+(v-.5)*.31;
   const twist=.009*sin(5*a+slope*1.76)+.003*cos(11*a-v*2.1)+.0022*cos(21*a+3*v);
   const thickness=.012*sin(PI*v)+.003*sin(3*PI*v+.68*cos(3*a));
   const y=.493+slope*.069+(v-.5)*.034-.022*cos(a+.54)-.018*sin(a*2+.784*slope)
      +.007*cos(4*a+slope)+.0017*cos(17*a+v)+.003*cos(a*7-slope*.91);
   return [(.179-.052*w+twist+thickness)*sin(a),y,(.156-.047*w+twist+thickness)*cos(a)]
  };
  loft(g,stole,[0x4b2734,0x542634,0x62313b,0x6b343e][k],CAPE,104,10);
  for(let j of [.045,.954])fillet(g,t=>stole(t,j),.00118,k%2?0x43262e:0x965456,CAPE,112,4);
  if(k!==2)continue;
  for(let j=0;j<39;j++){
   const u=.288+.011*j;
   fillet(g,t=>stole(u+.0055*t,.413+.209*t),.00051,0xb48065,CAPE,3,4)
  }
 }
 for(let s of [-1,1]){
  const gorget=(a,b)=>[s*(.048+.116*sin(a*PI*.85))*(.94+.18*b),.557+.072*a-.113*b,-.132+.248*a+.059*b*(a-.5)];
  loft(g,gorget,steelB,PLATE,24,7);fillet(g,t=>gorget(t,.015),.0043,brassA);
  fillet(g,t=>gorget(.046,t),.003,brassA);
  for(let i=0;i<5;i++)rivet(g,gorget(.08+i*.182,.087),.0038)
 }
 for(let d of [-1,1]){
  for(let j=0;j<4;j++){
   let width=[.17,.19,.20,.215][j],top=[.196,.259,.341,.49][j],height=j===3?.199:.112;
   const plate=(a,b)=>{
    const x=a*2-1,k=abs(x),q=k*k;
    const y=top-height*b+(j===3?.03*sin(PI*k)-.019*q:.044*k)+.055*k*b-.029*b*pow(1-k,4);
    const D=(j===3?.18:.144+j*.01)+.013*sin(PI*b)-.009*b;
    return [x*width*(1.004-.073*b),y,d*(D*sqrt(1-.85*q)+.025*pow(1-k,6)+.003*sin(3.6*PI*k)*sin(b*PI))]
   };
   loft(g,plate,boss?0x59443c:j===3?0x5f5c60:0x4b4749,PLATE,42,14);
   fillet(g,t=>plate(t,.98),.0042,brassA,PLATE,39,6);
   fillet(g,t=>plate(t,.927),.0016,0x897765,PLATE,33);
   for(let a of [.083,.19,.291,.71,.81,.916])rivet(g,plate(a,.892),.0047);
   if(j===3){
    fillet(g,t=>plate(t,.02),.004,silverA,PLATE,30);
    sprig(g,plate);gemMount(g,plate,.5,.48,boss?0xffb766:0xb995d5,.018)
   }
  }
  // Conforming diagonal belt, with couched thread.
  const path=(u,v)=>{
   const x=mix(-.154,.146,v)+.029*(u-.5);
   return [x,.511-v*.393+.024*(u-.5),d*(.213-.062*v-.054*(x/.16)**2+.014*sin(PI*v))]
  };
  loft(g,path,leatherA,HIDE,5,29);
  for(let a of [.056,.944])fillet(g,t=>path(a,t),.00172,0xbc8558,HIDE,19);
  for(let i=0;i<8;i++)rivet(g,path(.5,.086+i*.112),.0037);
  let p=path(.5,.713);p[2]+=.009*d;buckle(g,p,.023,-.06*d)
 }
 const fit=(u,v)=>{const a=u*TAU;return [.197*sin(a),.139-.084*v+.018*sin(a+.555),.171*cos(a)]};
 loft(g,fit,leatherA,HIDE,62,4);
 for(let j of [.039,.94])fillet(g,t=>fit(t,j),.0027,0xb07e54,HIDE,68);
 for(let j=0;j<28;j++)rivet(g,fit(j/28,.44),.005);
 buckle(g,[.025,.089,-.177],.052,-.161);
 for(let s of [-1,1]){
  lace(g,[[s*.15,.354,.136],[s*.162,.518,.104],[s*.151,.543,-.01],[s*.156,.485,-.133],[s*.14,.294,-.151]],.021,hideB,HIDE,24,8);
  let b=joint(g,s*.188,.026,.071);b.rotation.set(.15,s*.58,-s*.12);
  shape(b,0,-.023,0,.069,.093,.069,leatherA,HIDE,0,0,0,3);
  part(b,cube(),0,-.016,0,.113,.138,.091,0x563931,HIDE);
  let flap=(a,v)=>[(a-.5)*.121,.069-.099*v+.017*v*abs(2*a-1),.052+.021*sin(PI*v*.731)-.01*(a-.5)**2];
  loft(b,flap,0x754d3b,HIDE,10,12);
  for(let k of [0,1])fillet(b,t=>flap(k,t),.0024,0xc18f6a,HIDE,12);
  fillet(b,t=>flap(t,.99),.0023,0xc18f6a,HIDE,12);
  rivet(b,flap(.5,.773),.0078);buckle(b,[0,.028,.073],.018);
  for(let i=0;i<6;i++)for(let x of [.064,.936]){
   const t=.13+.132*i;
   fillet(b,v=>flap(x,t+v*.07),.0018,0xb89168,HIDE,2)
  }
 }
 // A tiny working astrolabe on a double chain.
 let r=joint(g,.172,-.107,.193);r.rotation.set(-.153,.39,-.121);
 for(let z of [-1,1]){
  let curve=new T.CatmullRomCurve3([V(.143+z*.033,.083,.143),V(.137+z*.022,-.02,.178),V(.169+z*.02,-.075,.189)]);
  for(let j=0;j<14;j++)part(g,hoop(.212,10),...curve.getPoint(j/13).toArray(),.0053,.008,.0053,brassA,PLATE,0,j%2*.97,.14)
 }
 for(let n of [.059,.046,.016])part(r,hoop(.061,36),0,0,0,n,n,n,brassA,PLATE);
 for(let i=0;i<8;i++)strip(r,[0,0,0],[.058*cos(i*.7854),.058*sin(i*.7854),0],.0029,brassA,PLATE);
 for(let i=0;i<24;i++)rivet(r,[.051*cos(i*PI/12),.051*sin(i*PI/12),0],.0029);
 shape(r,0,0,.007,.009,.012,.01,0xffd292,'lit')
}



// ---- 18-groom.js ----
// Combed from the irregular hairline into a loose knot. The front locks and
// fine flyaways have independent silhouettes in profile. Units here are mm.
function windswept(h,contour,trace,feminine=false){
 const random=rng(feminine?391123:158113),r=(a,b)=>mix(a,b,random());
 const shades=[0x19161a,0x201c20,0x261f21,0x201d20,0x2a2222,0x241e20];
 const tone=()=>shades[floor(random()*shades.length)];
 function cap(a,b,inflate=0){
  const top=1.569-.565*cos(a)+.022*cos(2*a)+.021*sin(7*a)+.207*smooth((-cos(a)-.112)/.32)
    +.031*cos(9*a-.41)+.012*sin(17*a+.71)+.007*cos(38*a);
  let v=top*b,t=sin(v),D=cos(v);
  inflate+=4.4*smooth((D-.055)/.4)+3.01*smooth((-cos(a)-.14)/.39);
  return [(83+inflate)*t*sin(a)-2*D,7+(113+inflate)*D,8-(116+inflate)*t*cos(a)]
 }
 loft(h,(a,b)=>{
  const p=cap(a*TAU,b),weight=smooth((p[1]-87)/34);
  p[1]+=weight*(8.71+1.02*cos(4*a*TAU)*b);
  return p.map(q=>q*.001)
 },0x211b1c,HAIR,91,43);
 function lock(path,w,loose=1,thin=5,sub=21){
  const curve=new T.CatmullRomCurve3(path.map(v=>V(...v)));
  const k=r(0,TAU),l=r(6,14);
  function width(t){return (.021+.979*pow(max(0,sin(PI*(.062+.937*t))),.735))*(1-.27*t)}
  const pts=Array.from({length:sub+1},(_,i)=>{
   const p=curve.getPoint(i/sub);
   // Front wisps follow the actual arc of the head instead of re-entering
   // it between two control points. Leave the roots inside the hair mass.
   if(p.z< -68&&abs(p.x)<68&&p.y>1&&p.y<89){
    const blend=smooth((83-p.y)/18)*smooth((p.y-1)/12)*smooth((68-abs(p.x))/12)*smooth((-p.z-68)/18);
    const surface=cheekZ(p.x,p.y)-1.32-w*.694;
    p.z=mix(p.z,min(surface,p.z),blend)
   }
   return p
  });
  function strand(t,dx,dy,dz,g){
   const p=pts[round(sub*t)],s=width(t),m=loose*sin(2.37*t);
   return [p.x+dx*s+g*m*sin(l*t+k),p.y+dy*s+g*m*cos(l*t+k),p.z+dz*s+m*g*sin((l-1.68)*t+k)]
  }
  if(w>1.1)trace(t=>strand(t,0,0,0,.47),t=>width(t)*w*.912,tone(),HAIR,sub,9,.528);
  for(let i=0;i<thin;i++){
   let a=TAU*(i+.18)/thin,u=w*r(.82,1.19),b=r(-1.04,1.05)*w,g=r(.241,1.69);
   let z=i%3===0?-.91*w:sin(a)*u,thick=(w>2?r(.202,.572):r(.122,.38))*(i===0?.62:1);
   trace(t=>strand(t,cos(a)*u,b,z,g),t=>max(.018,thick*width(t)),i%7?tone():0x392d2c,HAIR,sub,4)
  }
 }
 // The radial layers sweep up and back, then twist around the knot.
 for(let s of [-1,1]){
  for(let i=0;i<34;i++){
   const a=s*(i+.53)*PI/34;
   const path=[];
   for(let j=0;j<7;j++){
    let t=j/6,p=cap(a+s*t*.36,1.002-t*.89,-1.6+10.4*sin(PI*t)+r(-1.3,1.5));
    const dest=[-7+sin(a)*29,59+22*cos(a),106+9*sin(a)];
    const blend=smooth((t-.079)/1.01);
    let q=p.map((u,i)=>mix(u,dest[i],blend));
    if(q[2]>-58)q[2]+=21*sin(PI*t);
    q[1]+=17.7*sin(PI*t);
    path.push(q)
   }
   lock(path,r(3.1,6.16),1.15,4,17)
  }
  // Side layers sit in front of the ear and leave the lobe visible.
  for(let i=0;i<11;i++){
   let a=i/10,X=s*r(71,81),w=r(2.382,6.48);
   lock([[X*.21,107,-50],[X*.72,88,-64+a*49],[X*.976,52,-52+46*a],[X+7*s,31,-38+83*a],[X+6*s,17-7*a,-28+139*a],[X*(1.07-.47*a),-31+108*a,-29+142*a-(i===1?13:0)]],w,2.65,6)
  }
  for(let i=0;i<10;i++){
   const X=s*r(58,78),z=r(10,42),t=i/10;
   lock([[X,51,z],[X*1.14,27,z+14],[X*1.1,-15,z+27],[X,-53,z+21],[X*1.08,-84-t*22,z+9],[X*r(.83,1.32),r(-117,-75),z+23]],r(2.63,6.26),3.19,6)
  }
  for(let i=0;i<6;i++){
   const X=s*r(60,74),z=r(-72,-49),lo=r(-61,-30);
   lock([[X*.48,81,-75],[X*.889,51,-74],[X,16,z],[X*1.02,-7,z+9],[X*.969,lo+12,z+13],[X*r(.92,1.19),lo,z+r(7,29)]],r(.427,2.817),1.944,5)
  }
 }
 // A few curved locks grow behind the ear rather than crossing its bowl.
 for(let s of [-1,1])for(let j=0;j<8;j++){
  const z=r(15,33),x=r(68,78)*s;
  lock([[x,71,14],[x*1.09,37,20],[x*1.047,1,z+2],[x,-24,z+3],
    [x*.978,-41,z-3],[x*.91,-63-r(0,27),z+13]],r(1.92,4.19),2.13,5,19)
 }
 // Layered sideburns break the abrupt hairline without covering the earlobe.
 for(let sign of [-1,1])for(let j=0;j<15;j++){
  const t=j/14,x=sign*r(70.7,76.8),z=-47+28*t+r(-3.2,1.7);
  const y=-30.6+14*t+r(-6,8);
  lock([[x*.851,65,z-12],[x*.971,39,z-1.41],[x*1.019,18,z+1.42],
    [x*1.023,4,z+4.981],[x*1.014,-9.24,z+7.08],[x*.962,y,z+r(2,6)]],
    r(.673,2.55),1.388,4,16)
 }
 // Off-centre part. The longest strand breaks the brow at screen right.
 let fore=[
  [[13,99,-63],[1,96,-78],[-16,81,-92],[-37,58,-97],[-49,34,-87],[-46,7,-80],[-55,-13,-79]],
  [[8,95,-61],[12,88,-82],[5,70,-98],[1,48,-101],[-7,29,-105],[-4,8,-104]],
  [[20,99,-69],[34,96,-75],[53,79,-79],[57,51,-85],[63,14,-73],[75,-27,-61],[72,-58,-50]],
  [[19,92,-62],[33,78,-82],[38,53,-94],[49,16,-89],[57,-8,-83],[57,-28,-80]],
  [[6,105,-57],[-22,94,-78],[-48,80,-87],[-55,45,-86],[-70,14,-65],[-77,-21,-49]],
  [[20,101,-47],[56,84,-59],[68,57,-62],[78,22,-63],[89,9,-49],[86,-29,-47],[94,-43,-31]],
  [[4,101,-60],[-39,87,-68],[-66,58,-68],[-81,17,-60],[-76,-11,-49],[-84,-33,-31]]
 ];
 for(let i=0;i<fore.length;i++){
  let p=fore[i];
  if(feminine&&i===1)p=p.map(([x,y,z],j)=>[x+sin(j*.53)*11.3,y+j*1.47,z]);
  lock(p,i===1?1.224:3.91,i===1?.873:1.49,11,29);
  for(let j=0;j<3;j++){
   let u=r(-6,7),v=r(-5,6);
   const q=p.map(([x,y,z],l)=>[x+u+1.97*sin(.83*l+j),y+v+.847*cos(l+1.271*j),z+r(-1.9,1.9)]);
   lock(q,r(.47,1.58),.918,5,25)
  }
 }
 // Interleaved, tapered layers above the frontal hairline. Roots start
 // under the cap and separate into grouped ribbons, then individual strands.
 for(let i=0;i<28;i++){
  const a=-1.16+(i+.6)*.0822+r(-.017,.029),s=a<-.154?-1:1;
  const length=r(6.9,25.8)+(feminine?3:0)+4*abs(a);
  const p=cap(a,.98,3.7),u=s*r(7.7,19);
  const root=cap(a-.14*s,.623,8.5);
  let curve=a<-.17?.65:1.;
  let path=[root,cap(a-.08*s,.86,6.7),p,
    [p[0]+u*.426,p[1]-.46*length,p[2]+s*u*(abs(a)-.39)-1.86],
    [p[0]+u,p[1]-.899*length,p[2]+s*u*1.62*(abs(a)-.32)-1.71],
    [p[0]+u*curve,p[1]-length-3.63,p[2]+s*u*1.92*(abs(a)-.39)-.63]];
  lock(path,r(1.46,3.65),.93,4,17)
 }
 for(let j=0;j<9;j++){
  let t=j/8,s=j<3?-1:1,w=r(1.42,3.94);
  let x=-15+4*j,y=r(20,36);
  lock([[x,109,-53],[x+5,91,-79],[x+s*12,71,-96],
    [x+s*(13+15*t),53,-98+9*t],[x+s*(16+14*t),y,-103+12*t],
    [x+s*(17+17*t),y-8-r(1,9),-100+13*t]],w,.932,5,19)
 }
 if(feminine){
  for(let j=0;j<33;j++){
   const a=j*2.398,x=cos(a),z=sin(a),y=r(-327,-189);
   lock([[34*x,57,121+21*z],[22*x,29,145+21*z],[47*x+5,-55,155+29*z],
    [46*x+17,-106,185+32*z],[64*x-11,y*.7,201+35*z],[83*x-28,y-15,228+36*z]],r(2.87,7.55),2,5,23)
  }
  for(let s of [-1,1])for(let j=0;j<6;j++){
   let t=r(-11,9);
   lock([[44*s,89,-49],[73*s,35,-41+t],[82*s,-17,-46+t],[78*s,-54,-41+t],[84*s,-91,-29+t],[65*s,-135,-54+t]],r(.41,1.98),2.77,6)
  }
  for(let i=0;i<4;i++)contour([[-24,88,105],[-33,50,154],[-16,33,158],[24,57,131],[16,78,108]].map(([x,y,z])=>[x,y+i*1.87,z]),.89,brassB,PLATE,29)
 }
 // The crown grows out from the part and separates by the temples.
 // The shorter layer masks the broad cap when the camera is level.
 for(let j=0;j<42;j++){
  const a=-1.68+j*.079+r(-.054,.062),s=a<-.12?-1:1;
  const v=r(.838,1.077),z=r(.15,.44),w=r(.785,2.87);
  let path=[];
  for(let i=0;i<=7;i++){
   let t=i/7,q=cap(a+z*s*(t-.463)+.048*sin(t*5.8+a),.092+t*(v-.09),2.97+8.67*sin(t*PI));
   q[0]+=s*4.11*sin(4.2*t)+s*t*t*1.273;
   q[1]+=2.261*sin(7.8*t+a);path.push(q)
  }
  lock(path,w,r(1.097,2.131),3,16)
 }
 for(let s of [-1,1])for(let i=0;i<14;i++){
  let a=i/13,p=r(-3.81,6.87),x=r(74,82);
  lock([[s*43,101,-19+29*a],[s*73,74,-21+43*a],
   [s*(x+4),46,-23+51*a],[s*(x+9),33,-17+56*a+p],
   [s*(x+7),24,-5+55*a+p],[s*(x+5),11+7*a,11+52*a],
   [s*(x-2),-9+24*a,17+53*a]],r(.84,2.913),1.82,3,19)
 }
 // Nape, windswept ends and looped back knot.
 for(let j=0;j<13;j++){
  let a=TAU*j/13,x=sin(a)*55,z=cos(a)*25;
  lock([[x,66,71],[x*.86,29,88],[x,-15,89],[x*1.06,-54,82+z*.4],[x*1.03,-89,77+z*.4],[x+12,r(-158,-111),103+z]],r(3.18,6.74),2.427,5)
 }
 shape(h,-.009,.059,.119,.044,.043,.041,0x221b1f,HAIR,0,.11,.23,3);
 for(let j=0;j<23;j++){
  let a=j*TAU/23,t=r(-.41,.35),pts=[];
  for(let i=0;i<=9;i++){
   const q=i/9,b=q*PI*1.78-.98;
   let v=(25.6+19*cos(b))*sin(a+q*1.97),u=(26.153+20*cos(b))*cos(a+q*1.97);
   pts.push([-8+u+t*5,54+v+4.7*sin(b),126+34.4*sin(b)])
  }
  lock(pts,r(3.24,5.72),1.63,5)
 }
 for(let j=0;j<21;j++){
  let a=r(-PI,PI),f=r(1.04,1.21);
  trace(t=>cap(a+.411*t,mix(.23,f,t),6.26+2.03*sin(2*PI*t)+2.19*sin(14*t+a)),t=>.14*(1.17-t),tone(),HAIR,19,3)
 }
}


// ---- 18-lamellae.js ----
// Curved, articulated lames. The two pauldrons and sabatons attach to limbs
// and move independently of the torso, straps and half-cloak.
function brigandine({s,arm,elbow,hip,knee,hand},boss,slot=0){
 const left=s<0,gold=boss?0xb67853:brassA;
 if(!slot||slot===2){
 loft(arm,(u,v)=>{let a=u*TAU,r=.082+.013*sin(v*PI)-.013*v+.004*cos(5*PI*v+2*sin(a));
  return [s*.013+r*cos(a),-.056-.273*v,(r+.009)*sin(a)]},0x71675b,MAIL,32,24);
 // Around the exposed upper arm, real interlocked chain links.
 if(!boss)for(let j=0;j<8;j++)for(let i=0;i<24;i++){
  const a=(i+(j%2)*.5)*TAU/24,t=.422+.061*j,r=.082+.013*sin(t*PI)-.013*t+.004*cos(5*PI*t+2*sin(a));
  part(arm,hoop(.137,9),s*.013+(r+.002)*cos(a),-.056-.273*t,(r+.011)*sin(a),.0119,.0103,.012,(i+j)%3===0?0x877762:0x494440,PLATE,(j%2-.5)*1.4,PI*.5-a,.23)
 }
 for(let i=0;i<3;i++){
  let k=2-i;
  const quill=(u,v)=>{
   const a=(u-.5)*4.56,r=.111+.013*i+.009*sin(v*PI);
   const edge=pow(.5+.5*cos(8*PI*u),5),h=.149-.051*k;
   const y=h-.108*v-.038*(1-cos(a))+.024*(1-v)*edge-.036*edge*v;
   return [s*(.015+(r+.009*v)*cos(a)*(.54+.46*sqrt(v))),y-.03*cos(a),(.143+.005*i)*sin(a)*(.58+.42*sqrt(v))]
  };
  loft(arm,quill,k===0?0x676269:k===1?0x514b54:0x413d41,PLATE,52,14);
  fillet(arm,t=>quill(t,.999),.0048,gold,PLATE,55,7);fillet(arm,t=>quill(t,.903),.002,0x967b61,PLATE,54);
  for(let t of [.04,.126,.214,.298,.371,.629,.70,.784,.88,.96])rivet(arm,quill(t,.82),.0048,silverA);
  if(i===2){
   shape(arm,.016*s,.056,0,.124,.08,.134,steelB,PLATE,0,0,-.14*s,4);
   fillet(arm,t=>quill(t,.01),.0037,brassA,PLATE,44);
   for(let a of [.08,.25,.5,.75,.92]){
    fillet(arm,t=>quill(a+.012*sin(t*PI),t),.0037,gold,PLATE,18);
    for(let j of [-1,1]){
     fillet(arm,t=>quill(a+j*.063*t,.79-.45*t+.1*sin(PI*t)),.0029,gold,PLATE,13);
     fillet(arm,t=>quill(a+j*.061*t,.61-.46*t-.03*sin(PI*t)),.0017,brassB,PLATE,10)
    }
   }
  }
 }
 if(left||boss){
  for(let j=0;j<12;j++){
   let a=j*2.39,h=.033+.118*(j===4?1:rd(.06,.61)),x=sin(a)*.044,z=.096*cos(a);
   const p=[s*(.043+x),.098,z],q=[s*(.095+x*1.87),.127+h*(boss?1:.787),z*1.33+.019];
   quartzTip(arm,p,q,rd(.011,.026),boss?0xe7946a:pick([0xa593ad,0xe3c9ef,0x806ca1,0xb4accd]));
   rivet(arm,p,.015,gold)
  }
  for(let i=0;i<4;i++){
   let x=.02*i;
   const tip=(u,v)=>[s*(.009+x+.021*u),.085-.11*v+.008*sin(u*13+i)*pow(v,7),-.144-.003*i+.017*pow(v,2)];
   loft(arm,tip,[0x773d47,0x37556b,0x596442,0xa47d4b][i],QUILT,9,7)
  }
 }
 // Layered cuffs with a pointed ridge.
 shape(elbow,0,-.013,.038,.083,.089,.081,steelB,PLATE,0,0,0,3);
 for(let j=0;j<3;j++){
  const r=.063+j*.009;
  const cuff=(u,v)=>{let a=TAU*u,q=pow(max(0,cos(a)),7);
   return [s*((r+.008-.004*v)*cos(a)), -.181+.072*j-.102*v+q*(.061-.093*v), (r+.018-.009*v)*sin(a)]};
  loft(elbow,cuff,j===2?steelA:steelB,PLATE,34,10);
  for(let t of [.04,.968])fillet(elbow,u=>cuff(u,t),.0034,gold,PLATE,36);
  for(let u of [.09,.91,.26,.74])rivet(elbow,cuff(u,.24),.0052,silverA);
  for(let a of [0,.125,.875])fillet(elbow,t=>cuff(a,t),.0026,0x867c72,PLATE,10);
  for(let d of [-1,1])fillet(elbow,t=>cuff(.14*t*d,.28+.32*t),.0026,brassA,PLATE,9)
 }
 for(let j=0;j<4;j++){
  const z=-.038+j*.026;
  for(let t=0;t<3;t++){
   let a=t*.39,y=-.052-t*.028;
   shape(hand,(.018-.008*t*t)*s,y,z,.024-t*.004,.024,.013,t===0?steelA:steelB,PLATE,0,0,-a*s,2);
   rivet(hand,[(.039-.009*t*t)*s,y,z],.0047,brassA)
  }
 }
 shape(hand,.039*s,-.02,0,.021,.05,.056,steelB,PLATE,0,0,0,3);
 }
 if(!slot||slot===3){
 // Embroidered tassets follow each thigh.
 wrapPart(hip,0,-.283,.011,.104,.277,.116,0x716557,MAIL,1.057);
 for(let i=0;i<7;i++){
  const a=(i-3)*.617;
  const skirt=(u,v)=>{
   const q=(u-.5)*.97+a,r=.12+.042*v+.012*cos(PI*u*3+v*3);
   let y=.024-v*(.386+.08*sin(i*2+s)+.078*(1-cos(a))+.057*(u-.5))+.031*pow(v,6)*abs(sin(27*u+i)+.4*cos(u*67));
   return [s*(r*cos(q)+.029*v),y,(r+.034)*sin(q)+.044*v]
  };
  const c=[0x977e65,0x4d5158,0x723940,0x3f3c44,0x746153,0x474855,0x716454][i];
  loft(hip,skirt,c,QUILT,24,19,(u,v,x)=>v>.81&&x%11===5&&v>.94-.04*sin(x*i));
  fillet(hip,t=>skirt(.064,t),.0021,0xbb895b,HIDE,16);
  fillet(hip,t=>skirt(t,.89),.0027,0xa97856,HIDE,24);
  if(i%2===0){
   sprig(hip,skirt,.52);
   for(let j=0;j<2;j++){
    let edge=u=>.19+u*.203+j*.085;
    fillet(hip,u=>skirt(u,edge(u)),.011,0x573a30,HIDE,14,7,.56);
    rivet(hip,skirt(.51,edge(.51)),.0057)
   }
  }
 }
 }
 if(!slot||slot===4){
 // Greaves, buckles, ankle lames, welt and sole.
 wrapPart(knee,0,-.187,.009,.074,.322,.083,hideB,HIDE,1.218);
 for(let i=0;i<3;i++){
  let y=-.096-.077*i;
  wrapPart(knee,0,y,.008,.091-.004*i,.04,.106-.004*i,0x664439,HIDE,1.036,-.06*s);
  buckle(knee,[s*.044,y,.098-.004*i],.018,s*.4)
 }
 for(let i=0;i<3;i++){
  const greave=(u,v)=>{let x=u*2-1,q=abs(x);
   return [x*(.101-.009*i)*(1-.12*v),.054-.103*i-.147*v+.049*q+.018*(1-v)*(1-q),-.122-.032*(1-q)+.024*i+.067*q*q+.019*v]};
  loft(knee,greave,steelA,PLATE,28,11);
  fillet(knee,t=>greave(t,.991),.004,gold,PLATE,24);
  if(i===0){sprig(knee,greave,.68);gemMount(knee,greave,.5,.51,0x837b95,.012)}
  else fillet(knee,t=>greave(.5,t),.0034,0x8f7960,PLATE,8)
 }
 if(slot){
  const rim=(u,v)=>{
   let a=TAU*u,r=.074+.005*cos(5*a)*v+.008*cos(2*v*PI);
   return [r*sin(a),-.299-.122*v+.011*cos(a),.006+1.083*r*cos(a)]
  };
  loft(knee,rim,hideB,HIDE,43,18);
  for(let t of [.175,.37,.773])fillet(knee,a=>rim(a,t),t===.37?.002:.0056,t===.37?gold:leatherA,t===.37?PLATE:HIDE,37);
  buckle(knee,rim(.211*s,.332),.0126,-s*.19)
 }else{
 wrapPart(knee,0,-.439,-.048,.092,.056,.176,0x2d2727,HIDE,1.04);
 part(knee,cube(),0,-.463,.045,.109,.042,.104,0x302a27,HIDE);
 shape(knee,0,-.384,-.141,.087,.055,.096,steelB,PLATE,0,0,0,3);
 for(let j=0;j<3;j++){
  const f=(u,v)=>[.086*cos(PI*u),-.369+.066*sin(PI*u)-.045*v-j*.022,-.037-j*.044-.044*v];
  loft(knee,f,steelB,PLATE,18,6);fillet(knee,t=>f(t,1),.0034,gold,PLATE,18)
 }
 fillet(knee,t=>[.092*sin(TAU*t),-.422,-.052+.18*cos(TAU*t)],.004,brassB,PLATE,36)
 }
 }
}
function keeperCrown(h,g){
 part(h,profile([[-.179,.063,.103],[-.071,.143,.15,-.01],[.046,.152,.154],[.153,.115,.116],[.246,.015,.045]],32),0,0,0,1,1,1,0x332e31,PLATE);
 for(let s of [-1,1]){
  const visor=(a,b)=>{let r=.16+.013*sin(b*PI);
   return [s*(.009+.14*a),.055-.235*b+.048*a,-r+.09*a*a-.057*b*(1-a)]};
  loft(h,visor,0x685449,PLATE,23,9);
  for(let a of [0,.42,.83])fillet(h,t=>visor(a,t),.0057,brassA);
  for(let b of [0,1])fillet(h,t=>visor(t,b),.0053,brassA);
  shape(h,.056*s,.003,-.176,.052,.009,.009,0xff9053,'lit',0,-.29*s,.29*s);
  for(let i=0;i<4;i++){
   let A=[.069*s,.075,.021+i*.022],B=[s*(.145+i*.03),.23,.044],C=[s*(.128+i*.037),.457-i*.058,.111+i*.04];
   lace(h,[A,B,C],t=>.024*(1-t*t),i===0?brassA:steelB,PLATE,18,9);
   quartzTip(h,B,C,.046,0xb16546)
  }
 }
 for(let k of [.469,.539,.566])part(g,hoop(.018,80),0,.574,.292,k,k,k,brassA,PLATE);
 for(let j=0;j<36;j++){
  let a=TAU*j/36,r=.595+(j%3===0?.142:.015);
  strip(g,[.474*sin(a),.574+.474*cos(a),.295],[r*sin(a),.574+r*cos(a),.299],.014,j%3===0?0xff9554:brassA,j%3===0?'lit':PLATE,.02)
 }
}


// ---- 18-motion.js ----
// Contact is expressed in actor-local metres. The player capsule is never
// displaced by a pose. One step starts at the heel, passes the ball, and
// leaves on the toes. The knee has a separate flexion axis.
const tuckAmount=t=>smooth(t/.215)*smooth((1-t)/.237);
// Sample the actual treads independently of stairHeight's smooth movement
// ramp. Both halves use their own travel direction, riser and landing.
function treadFrame(a){
 const b=indoorNow,p=player;
 if(!b?.flights||a!==hero||phase!=='play'||!p.ground||p.roll>0||ride)return null;
 const at=localAt(b,p.pos.x,p.pos.z);
 if(abs(at.x-stairX)>1.935||at.z>stairZ+.657||at.z<stairZ-b.travel-.66)return null;
 for(const f of b.flights){
  if(abs(at.x-f.x0)>.965)continue;
  const d=f.z1-f.z0,t=(at.z-f.z0)/d;
  const err=p.pos.y-.055-mix(f.lo,f.hi,clamp(t));
  if(abs(err)>.046)continue;
  const w=smooth(1-max(0,t-1,-t)*b.travel/.66);
  const yaw=p.face+b.a;
  return {f,d,t,w,sa:sin(yaw),ca:cos(yaw),pitch:(f.hi-f.lo)/b.travel}
 }
 return null
}
// Rest on the actual heel or toe of the visible boot. In local space the
// projection is affine, so compute its coefficients once per foot. The
// hand-laid treads overlap by 7 mm on either side.
function fitTread(a,s,tread,reach,side,angle){
 const {f,d,t,sa,ca}=tread,scale=a.g.scale;
 const ap=sin(angle),cp=cos(angle);
 const py=-.072*s,sp=sin(py),cy=cos(py);
 const centre=sa*(s*.1+side)*scale.x-ca*reach*scale.z;
 const k=f.steps/d,ux=sa*scale.x,uz=ca*scale.z;
 const xk=k*(ux*cy-uz*sp),zk=k*(ux*sp+uz*cy);
 const yk=ap*zk,rk=cp*zk;
 const centreStep=t*f.steps+centre*k+.007*abs(k);
 const stepHeight=(f.hi-f.lo)/(scale.y*f.steps),base=(f.lo-a.g.position.y+.03)/scale.y;
 let required=-1;
 a.limbs[s>0?1:0].ankle.traverseVisible(mesh=>{
  if(!mesh.isMesh)return;
  const p=mesh.geometry.attributes.position.array;
  for(let i=0;i<p.length;i+=3){
   const y=p[i+1],z=p[i+2],q=xk*p[i]+yk*y+rk*z+centreStep;
   const step=clamp(Math.ceil(q),0,f.steps);
   let support=base+stepHeight*step-y*cp+z*ap;
   if(q<=0||q>f.steps)support+=.011/scale.y;
   required=max(required,support)
  }
 });
 return required
}
function gaitAxis(a,roll){
 const p=player,length=p.vel.length();
 if(a!==hero||phase!=='play'||length<.05||roll||!p.ground)return {fwd:1,side:0};
 const s=sin(p.face),c=cos(p.face);
 return {fwd:(p.vel.x*s-p.vel.z*c)/length,side:(p.vel.x*c+p.vel.z*s)/length}
}
function paceScale(speed,axis,tread){
 const stair=tread?1-tread.w*clamp(.27*tread.pitch+.081,.17,.41):1;
 return max(.55,clamp(speed/3.52))*stair*(1-.632*axis.side**2)
}
function contactFraction(amount,run,tread){
 const level=mix(.512,.363,smooth((amount-.565)/.43));
 return mix(mix(level,.214,run),.512,tread?.w||0)
}
function stepRate(v,tread,axis){
 const run=clamp((v-3.52)/4.02),u=clamp(v/3.52);
 const stance=contactFraction(u,run,tread);
 const span=paceScale(v,axis,tread)*mix(.79,.851,run);
 return TAU*stance/max(.36,span*hero.g.scale.z)
}
function footwork(a,t,m,run,jump,roll,breath){
 const tread=treadFrame(a),axis=gaitAxis(a,roll);
 const climbing=tread?.w||0;
 const amount=clamp(m*1.11);
 const onGround=paceScale(3.9*m,axis,tread);
 const stance=contactFraction(amount,run,tread),u=clamp(amount/.55);
 const L=.441,K=.396;
 const step=t/TAU,fall=sin(PI*roll);
 const brace=tuckAmount(roll);
 let y=mix(.917+.004*breath,mix(.867-.027*cos(2*t),.859-.065*cos(2*t-1.77),run),u);
 const guard=guardWeight(a);
 y-=.062*guard*(1-.45*u);
 const feet=[];
 for(const {s} of a.limbs){
  let q=step+(s>0?0:.5);q-=floor(q);
  let swing=q>stance,phase=swing?(q-stance)/(1-stance):q/stance;
  let forward=mix(.329,.414,run),trail=mix(.461,.437,run);
  let arc=sin(phase*PI);
  let reach=swing?mix(-trail,forward,smooth(phase))-.092*arc:mix(forward,-trail,phase);
  let pitch=swing?mix(-.5,.198,smooth(phase))-.392*arc*(1+run):
    .198*(1-smooth(phase/.237))-.5*smooth((phase-.586)/.414);
  pitch*=amount*axis.fwd*(1-climbing*.63);
  let h=.108+max(.077*sin(pitch),-.176*sin(pitch))-.123*(1-cos(pitch));
  if(swing)h+=u*arc*(.127+.166*run)*(1.41-.825*phase);
  const travel=mix(0,reach,u)*onGround;
  reach=(1-u)*s*(.068+.181*guard)+travel*axis.fwd;
  const side=s*(mix(.049,.027+.02*arc,u)+.03*guard+.078*u*axis.side**2)+travel*axis.side;
  if(tread){
   const rest=fitTread(a,s,tread,reach,side,pitch);
   const arcHeight=swing?arc*(.166+.088*(1-phase))*u:0;
   const incline=tread.pitch*Math.sign(tread.d)*(tread.sa*(.1*s+side)*a.g.scale.x-tread.ca*reach*a.g.scale.z);
   const target=.175+incline/a.g.scale.y+arcHeight;
   const blended=swing?max(rest,mix(rest,target,smooth(arc*1.47))):rest;
   h=mix(h,blended,climbing)
  }
  feet.push({reach,h,side,pitch});
  // Lower the pelvis before heel strike rather than stretching a bone.
  y=min(y,h+sqrt(max(0,(L+K-.0014)**2-side*side-reach*reach))-.006)
 }
 const {body,chest,head}=a;
 if(tread)chest.rotation.x-=.103*climbing*u*max(0,-tread.ca*Math.sign(tread.d));
 body.position.y=y;body.rotation.set(0,0,0);
 chest.rotation.z=.024*sin(t)*u;head.rotation.z=-.017*sin(t)*u;
 if(roll){
  body.rotation.set(-TAU*mix(roll,smooth(roll),.59),.162*fall,-.302*brace*sin(roll*TAU+.93),'YXZ');
  chest.rotation.x=mix(chest.rotation.x,-.931-.137*fall,brace);
  chest.rotation.y=mix(chest.rotation.y,-.276,brace);
  chest.rotation.z=mix(chest.rotation.z,-.164,brace);
  head.rotation.x=mix(head.rotation.x,-.696,brace);
  head.rotation.y=mix(head.rotation.y,.256,brace)
 }
 for(let i=0;i<2;i++){
  const {s,hip,knee,ankle,arm,elbow}=a.limbs[i],{reach,h,side,pitch}=feet[i];
  const drop=y+.006-h,dist2=reach*reach+side*side+drop*drop;
  const fold=-Math.acos(clamp((dist2-L*L-K*K)/(2*L*K),-1,1));
  const want=atan2(reach,hypot(drop,side))-atan2(K*sin(fold),L+K*cos(fold));
  const forward=mix(want,s===-1?1.159:.163,jump);
  hip.rotation.set(mix(forward,1.888+s*(.188-.23*roll),brace),0,mix(atan2(side,drop),s*.207,brace),'ZXY');
  knee.rotation.set(mix(mix(fold,-1.083,jump),-2.329-.052*s,brace),0,0);
  const upright=new T.Quaternion().setFromEuler(new T.Euler(pitch,-.072*s,0,'YXZ'));
  ankle.quaternion.multiplyQuaternions(hip.quaternion,knee.quaternion).invert().multiply(upright);
  if(jump||brace)ankle.quaternion.slerp(new T.Quaternion().setFromEuler(new T.Euler(-.169,-.146*s,0)),max(jump,brace));
  if(roll){
   arm.rotation.set(mix(arm.rotation.x,s<0?1.216:.832,brace),s*.174*brace,mix(arm.rotation.z,.614*s,brace));
   elbow.rotation.set(mix(elbow.rotation.x,(s<0?1.51:1.845)+([1,2,6].includes(a.weapon)?.49:.27)*(s>0),brace),-.25*s*brace,-s*.616*brace)
  }
 }
}
// Take the lowest support of the dressed figure during the roll. Include
// the moving mantle, hair and headgear. The prop has its own wrist constraint.
function rollSupport(a){
 let low=Infinity;
 const visible=a.prop?.visible;
 if(a.prop)a.prop.visible=false;
 a.body.updateWorldMatrix(true,true);
 a.body.traverseVisible(mesh=>{
  if(!mesh.isMesh)return;
  const p=mesh.geometry.attributes.position.array,m=mesh.matrixWorld.elements;
  const x=m[1],y=m[5],z=m[9];let d=Infinity;
  for(let i=0;i<p.length;i+=3)d=min(d,p[i]*x+p[i+1]*y+p[i+2]*z);
  low=min(low,d+m[13])
 });
 if(a.prop)a.prop.visible=visible;
 return (low-a.g.position.y)/a.g.scale.y
}
function finishPosture(a,roll){
 gatherHem(a.hem,tuckAmount(roll));
 if(roll){
  const bottom=rollSupport(a);
  a.body.position.y+=max(0,-.021-bottom)-max(0,bottom+.021)*smooth(roll/.107)*smooth((1-roll)/.113)
 }
 const prop=a.prop;
 if(!prop)return;
 const {arm,elbow,hand}=a.limbs[1],rot=new T.Quaternion(),pivot=V();
 for(const j of [a.body,a.chest,arm,elbow,hand,prop]){
  pivot.add(j.position.clone().applyQuaternion(rot));
  if(j!==prop)rot.multiply(j.quaternion)
 }
 const inv=rot.clone().invert(),local=rot.clone().multiply(prop.quaternion);
 if(a.guardPose){
  const high=new T.Quaternion().setFromUnitVectors(up,V(-.67,.727,-.195).normalize());
  local.slerp(high,a.guardPose)
 }else if(a.cutPose){
  const {wide,arc,weight,release}=a.cutPose,azimuth=arc*(wide?1.31:1.64);
  const target=V(-sin(azimuth),wide?1.23-2.08*release:.31-.547*release,-cos(azimuth)).normalize();
  local.slerp(new T.Quaternion().setFromUnitVectors(up,target),weight)
 }
 if(roll){
  const along=new T.Quaternion().setFromUnitVectors(up,V(.314,.054,-1).normalize());
  local.slerp(along,smooth(roll/.16)*smooth((1-roll)/.18))
 }
 // Rotate about the hand, never unparent or shorten an equipped relic.
 // Use the visible model for both ends, including angled guards and finials.
 const mesh=prop.children[0];
 if(mesh?.isMesh&&pivot.y>.02){
  const p=mesh.geometry.attributes.position.array,axis=V(),mat=new T.Matrix4();
  for(let j=0;j<3;j++){
   const f=mat.makeRotationFromQuaternion(local).elements;
   let low=.013-pivot.y,k=-1;
   for(let i=0;i<p.length;i+=3){
    let d=f[1]*p[i]+f[5]*p[i+1]+f[9]*p[i+2];
    if(d<low){k=i;low=d}
   }
   if(k<0)break;
   const ray=V(p[k],p[k+1],p[k+2]).applyQuaternion(local),r=ray.length();
   const angle=Math.asin(clamp((.024-pivot.y)/r,-1,1))-Math.asin(clamp(ray.y/r,-1,1));
   axis.crossVectors(ray,up);if(axis.lengthSq()<1e-12)axis.set(1,0,0);
   local.premultiply(new T.Quaternion().setFromAxisAngle(axis.normalize(),angle))
  }
 }
 prop.quaternion.multiplyQuaternions(inv,local)
}
// Lining and its embroidery share the same rest-space coordinates. Gather
// the hem under the belt on a roll without lifting the skeleton by its skirt.
function gatherHem(hem,weight){
 if(!hem||weight===(hem.userData.fold||0))return;
 hem.userData.fold=weight;
 const mesh=hem.children[0],p=mesh.geometry.attributes.position,n=mesh.geometry.attributes.normal;
 if(!hem.userData.lining){
  const points=[];
  for(let i=0;i<p.count;i++){
   const x=p.getX(i),y=p.getY(i),z=p.getZ(i);
   if(y>.079)continue;
   const t=smooth((.079-y)/.169),weft=sin((y-.079)*46+z*2.7+x*3.6);
   const r=1+t*(.061*weft-.175*smooth((-y-.109)/.371));
   const k=(.079-y)*t*(.746+.039*weft);
   const X=x*r,Y=y+k,Z=z*r+.03*t;
   const normal=V(n.getX(i),n.getY(i),n.getZ(i)),crease=normal.clone();
   crease.y+=t*.77*cos((y-.079)*46+z*2.7+x*3.6);
   crease.normalize();
   points.push(i,x,y,z,X-x,Y-y,Z-z,normal.x,normal.y,normal.z,crease.x-normal.x,crease.y-normal.y,crease.z-normal.z)
  }
  hem.userData.lining=new Float32Array(points);
  p.setUsage(T.DynamicDrawUsage);n.setUsage(T.DynamicDrawUsage)
 }
 const v=hem.userData.lining;
 for(let j=0;j<v.length;j+=13){
  p.setXYZ(v[j],v[j+1]+weight*v[j+4],v[j+2]+weight*v[j+5],v[j+3]+weight*v[j+6]);
  n.setXYZ(v[j],v[j+7]+weight*v[j+10],v[j+8]+weight*v[j+11],v[j+9]+weight*v[j+12])
 }
 p.needsUpdate=n.needsUpdate=true
}


// ---- 18-portrait.js ----
// Young pilgrim. Separate lids ride over fixed corneas. The lips and orbital
// ridges meet a continuous skull. The guide is only sampled for pigmentation.
function pilgrimHead(h,feminine=false){
 const uv=(x,y)=>[(x+76.8)/153.6,(y+113.6)/182.4],positions=[],idx=[],tex=[],src=[],other=[],shift=[],mask=[],travel=[];
 function sheet(n,m,k,fn){
  sheetLod(travel,positions.length/3,n,m,k===5||k===0?3:2);
  for(let j=0;j<=m;j++)for(let i=0;i<=n;i++){
   let u=i/n,v=j/m,a=positions.length/3;
   let [x,y,z,dx=0,dy=0,dz=0,alpha=1]=fn(u,v);
   positions.push(x*mm,y*mm,z*mm);
   tex.push(u,v);
   if(k<2||k===3){
    let margin=smooth((y+111.5)/12)*smooth((67-y)/16)*smooth((-z-24)/23);
    alpha*=margin;
    let d=clamp(-x,-58,73),s=clamp(y,-111,65);
    src.push(...uv(d,s));other.push(...uv(abs(d),s))
   }else{src.push(0,0);other.push(0,0)}
   shift.push(dx*mm,dy*mm,dz*mm);mask.push(k,alpha);
   if(i*j)idx.push(a-n-2,a-n-1,a,a-n-2,a,a-1)
  }
 }
 sheet(246,186,0,(u,v)=>{
  const a=PI*(2*u-1),y=mix(-112,111.215,v);
  const [x,Y,z]=skullPoint(a,y),eye=eyeLine(abs(x),Math.sign(x));
  const r=pow(max(0,sin(PI*eye.u)),.71);
  const socket=r*gauss(0,y-eye.mid,1,3.87);
  let w=1-smooth((abs(x)-61.46)/13)-smooth((y-46)/37);
  return [x,y,z+(z< -41?3.7*socket:0),0,0,0,clamp(w)]
 });
 let strandParent=h;
 function trace(fn,r,c,m,n=18,k=5,flat=1){
  return fillet(strandParent,t=>fn(t).map(z=>z*.001),typeof r==='number'?r*.001:t=>r(t)*.001,c,m,n,k,flat)
 }
 function contour(path,r,c,m,n=17,sides=5){
  lace(strandParent,path.map(a=>a.map(x=>x*.001)),typeof r==='number'?r*.001:t=>r(t)*.001,c,m,n,sides)
 }
 for(let s of [-1,1]){
  function globe(u,v){
   const d=15.22+31.56*u,x=d*s,edge=eyeLine(d,s),f=pow(max(.00001,sin(u*PI)),.739);
   let y=mix(edge.top,edge.bottom,v);
   // The medial canthus is behind the bridge. The lateral corner turns back.
   let z=cheekZ(x,edge.mid)-(6.312*f+1.34*f*(1-(2*v-1)**2)+.19);
   z=min(z,cheekZ(x,y)-.36-.48*f);
   return [x,y,z,0,mix(edge.top,edge.bottom,.808)-y,-.253*f]
  }
  sheet(49,17,2,globe);
  for(let k of [0,1]){
   const lid=(u,t)=>{
    let [x,y,z,dx,dy,dz]=globe(u,k),f=pow(max(0,sin(PI*u)),.57);
    const side=k===0?1:-1;
    y+=side*f*(k?5.76:7.74)*t;
    const skin=cheekZ(x,y);
    let z0=mix(z-.15,skin+.016,smooth(t))-1.09*f*sin(PI*t);
    return [x,y,z0,0,dy*(1-smooth(t)),-f*(1-t)*(.36+.31*sin(t*PI)),1]
   };
   sheet(55,12,1,lid);
   // Edge of the lower meniscus.
   if(k===1)trace(t=>lid(t,.024).slice(0,3),t=>.032+.11*sin(PI*t),0x714942,HIDE,37,5)
  }
  for(let j=0;j<18;j++){
   let u=.35+.616*j/18;
   let [x,y,z]=globe(u,0);
   trace(t=>[x+s*t*(.34+1.19*u),y+1.28*t*t,z-1.01*t],t=>.113*(1.013-t),0x342529,HAIR,6,3)
  }
  // Lateral nasal sill. Curved recess instead of a sphere or dot.
  sheet(29,8,4,(u,v)=>{
   let t=u*2-1,x=s*(8.96+4.712*t),y=-39.308+t*1.114+(v-.5)*3.451*sqrt(max(0,1-t*t));
   return [x,y,cheekZ(x,y)-.143-.134*sin(v*PI)]
  });
  // Brow shafts grow at separate angles. The outer third fans down.
  for(let j=0;j<(feminine?68:98);j++){
   let a=rd(.008,.972),b=rd(-1,1),length=rd(2.17,4.882);
   let x=11.26+a*39.01;
   let y=(feminine?15.1:12.92)+a*5.35+3.41*sin(a*PI)-a*a*a*4.079+b*(feminine?1.49:2.34)*pow(sin(PI*a),.361)+.545*s;
   let tilt=(.721-a*1.38+b*.192);
   const at=t=>{
    let q=s*(x+length*t*(.45+.53*smooth(a*2.73))),F=y+length*t*tilt+.512*sin(PI*t);
    return [q,F,cheekZ(q,F)-.194-.323*sin(PI*t)]
   };
   const thick=rd(.122,.203);
   trace(at,t=>thick*(1.113-t),pick([0x513c34,0x47352d,0x413132,0x59423b]),HAIR,7,4)
  }
  // One fused auricle. The relief is embossed in a two-sided, closed surface.
  // A sunken concha does not become a hole looking through the back of the head.
  for(let back of [false,true])sheet(88,43,5,(u,v)=>{
   const a=u*TAU,co=cos(a),si=sin(a),r=v;
   const y=-17.18+27.97*co*r+1.14*r*r;
   const z=-2.63+6.57*r*co+(14.72+3.52*co)*si*r;
   const X=72.36+2.42*co*r+.291*(z+2)-1.56*gauss(y+43,0,5,1);
   // Compress the ridge towards the jaw, join it softly into the rounded lobe.
   const top=smooth((y+41.7)/22);
   const helix=(1.87+1.41*top)*gauss(r-.838,0,.103+.094*(1-top),1);
   const inner=1.34*gauss(r-.517,co-.18,.166,1.04)*smooth((z+9)/9);
   const crease=gauss(r-.689,0,.093,1)*top*smooth((z+13)/9);
   const ridge=1.53*gauss(z-3.82-.123*(y+16),y+16,2.396,10.56);
   const bowl=-1.76*gauss(y+21,z+4.61,8.93,5.47)-.53*gauss(y+13,z-4.61,12.23,4.98);
   const lobe=2.91*gauss(y+37,z+6,9.11,8.87);
   const fold=helix+inner+bowl+lobe-.842*crease+ridge+2.17*gauss(y+20,z+13,4.45,3.46)
     +.981*gauss(y+7,z+3+(y+7)*.32,8.31,2.95);
   const v2=sqrt(max(0,1-v**4));
   const x=X+(back?-11.33:5.92+fold)*v2;
   return [s*x,y,z,0,0,0,back?.173:.456+.243*v+.094*fold-.21*(1-v2)]
  });
  // Fine beard hairs over the lower cheek and chin.
  if(!feminine)for(let j=0;j<127;j++){
   let x=s*rd(1,62),y=rd(-106,-57),w=hermiteSection(headSections,y)[0];
   if(abs(x)>w*.935||abs(x)<26&&y< -57&&y> -78)continue;
   if(y> -74&&abs(x)<48&&choose(.44))continue;
   let d=rd(.21,1.012),a=rd(-.36,.53);
   trace(t=>{
    let X=x+a*t,Y=y-d*t;
    return [X,Y,cheekZ(X,Y)-.17-.13*t]
   },t=>.068*(1-.52*t),pick([0x6b5345,0x664d40,0x635046]),HAIR,2,3)
  }
 }
 for(let k of [0,1]){
  const fold=(u,v)=>{
   let x=(u-.5)*50.84,f=sin(PI*u);
   let {top,bottom,cent}=lipLine(x);
   let y=mix(cent,k?bottom:top,v),z=cheekZ(x,y)-.049-(.44+.48*sin(PI*v))*f-.121*sin(111*u)*f*sin(PI*v);
   return [x,y,z]
  };
  sheet(71,15,3,fold);
  if(k)trace(t=>fold(t,.018),t=>.113+.259*pow(sin(PI*t),.487),0x392126,HIDE,52,5)
 }
 // Incised cheek line follows the cheekbone. The skin is slightly raised at
 // the healed edge. Streaks are hair-thin and taper independently.
 if(!feminine)for(let i=0;i<2;i++)trace(t=>{
  let x=-58.3+21.7*t+sin(t*12.31)*.37,y=-17.77-28.66*t+sin(t*7.91)*.81+i*.477;
  return [x,y,cheekZ(x,y)-.112]
 },t=>.021+(i?.238:.427)*sin(PI*pow(t,.618))*(1+.22*sin(27*t)),i?0xad7861:0x692735,HIDE,32,4);
 dressIndices(dermalMesh(h,positions,idx,tex,src,other,shift,mask),travel);
 strandParent=joint(h);strandParent.name='发束';
 windswept(strandParent,contour,trace,feminine)
}



// ---- 18-relics.js ----
// These artefacts are fictional manifestations of the school's lost memories.
function relicModel(g,i){
 const light=arms[i][8],metal=origins[i]?.[6]||0xb793c5;
 const loop=(x,y,z,r,t,c,a=0,b=0,d=0,m=PLATE)=>part(g,hoop(t,42),x,y,z,r,r,r,c,m,a,b,d);
 if(i===5){
  const fn=t=>[.026*sin(t*4.1)-.011,t-.157,.012*cos(t*8.3)+.004];
  fillet(g,fn,t=>.022+.021*t+.003*sin(t*41),0x72503a,HIDE,35,12);
  for(let j=0;j<9;j++){
   const f=t=>{let p=fn(t),r=.022+.021*t,a=TAU*j/9+.26*sin(t*11+j);return [p[0]+r*sin(a),p[1],p[2]+r*cos(a)]};
   fillet(g,f,t=>.002+.002*t,0x453327,HIDE,24);
   if(j<3)lace(g,[f(.73+j*.05),[.08-j*.07,.702,.062],[.123-j*.12,.78,.094]],t=>.017*(1.02-t),0x493226,HIDE)
  }
  quartzTip(g,[0,.786,0],[.046,.973,-.014],.027,0xeaa65d);
  return
 }
 const length=[.61,.71,1.067,.82,.78,.74,.91][i];
 const bottom=i===2?-.798:i===3?-.48:-.166;
 wrapPart(g,0,.5*(bottom+.095),0,.018,.095-bottom,.018,0x302426,HIDE,1);
 for(let j=0;j<13;j++)wrapPart(g,0,j*.012-.074,0,.0196,.0078,.0196,j%5?hideB:metal,j%5?HIDE:PLATE,1,.13);
 shape(g,0,bottom,0,.031,.046,.029,metal,PLATE,0,0,0,2);
 for(let s of [-1,1])for(let j=0;j<3;j++)wrapPart(g,0,s*(.085+.017*j),0,.023+j*.002,.011,.024+j*.002,j===1?light:metal,j===1?'lit':PLATE,1);
 if(i===0||i===4){
  const len=length+.225;
  const edge=(u,t)=>{
   let a=u*TAU,r=(i===4?.023:.044)*(.87+.13*cos(t*4.2))*(1-smooth((t-.75)/.25));
   return [r*sin(a),.111+t*len,.014*cos(a)*(1-.86*t)*(1-.65*abs(sin(a)))]
  };
  loft(g,edge,i===4?0xa1a58b:0x959498,PLATE,16,31);
  for(let s of [-1,1]){
   fillet(g,t=>edge(.25*s,t),t=>.00151*(1-t*t),silverA,PLATE,23,4);
   fillet(g,t=>edge((s+1)*.25,t*.77),t=>.002*(1-t*t),light,'lit');
   const wing=(u,v)=>{
    let x=u*.186;
    return [s*x,.134+.064*u*u+.019*sin(u*PI)-(v-.5)*(.061-.047*u),.018*sin(PI*v)]
   };
   loft(g,wing,metal,PLATE,21,8);fillet(g,t=>wing(t,.02),.0032,brassA);
   for(let j=0;j<3;j++)rivet(g,wing(.18+.21*j,.31),.0049);
   if(i===4)for(let j=0;j<4;j++){
    let a=PI*(j/4+s*.5+.5);
    const fold=(t,q)=>[.066*(1-t)*cos(a+q*.799),.135+t*.529,.066*(1-t)*sin(a+q*.799)];
    loft(g,fold,j%2?0x425043:0x653e39,QUILT,17,6);
    fillet(g,t=>fold(t,0),.0027,metal)
   }
  }
  loop(0,.152,0,.043,.171,metal,0,0,PI*.25);
  quartzTip(g,[0,.101,-.026],[0,.218,-.031],.021,light);
  if(i===4)lace(g,[[0,-.113,0],[.018,-.214,0],[.089,-.239,.013],[.115,-.167,0]],.015,metal,PLATE,23,9)
 }else{
  wrapPart(g,0,.5*length,0,.024,length,.024,0x524133,HIDE,.79);
  for(let j=0;j<8;j++){
   const q=(j+.5)/8;
   wrapPart(g,0,q*length,0,.026,.017,.026,j===6?light:metal,j===6?'lit':PLATE,1);
   for(let s of [-1,1])fillet(g,t=>[s*.023*cos(PI*t),(q+t*.12)*length,.023*sin(PI*t)],.0028,metal)
  }
  if(i===3){
   for(let j=-2;j<=2;j++){
    const x=j*.086,y=length-.046;
    const shell=(a,b)=>{
     const v=TAU*b,r=.129+(abs(j)===2?.044:0)+.009*sin(a*PI);
     return [x+(a-.5)*.091,y+r*cos(v),r*sin(v)]
    };
    loft(g,shell,abs(j)===2?0x60575a:0x4c4648,PLATE,8,8);
    for(let v of [.084,.95])fillet(g,t=>shell(v,t),.005,abs(j)===1?light:metal,abs(j)===1?'lit':PLATE,8,6);
    if(abs(j)===2)part(g,cylinder(8,1),x+Math.sign(j)*.055,y,0,.17,.025,.17,steelB,PLATE,0,0,PI/2)
   }
   for(let s of [-1,1])for(let j=-1;j<2;j++){
    part(g,hoop(.139,4),0,length-.038,s*.145,.077,.113,.089,metal,PLATE,0,0,.15*j);
    quartzTip(g,[0,length-.087,s*.13],[0,length+.062,s*.169],.04,light)
   }
  }else{
   const y=length+.091,r=i===1?.114:i===6?.214:.197;
   for(let j=0;j<4;j++){
    let v=r*(1-.086*j);
    loop(0,y,0,v,.031+.008*j,j===2?light:metal,j===2?.82:.25-.29*j,.69*j,PI*.5*j,j===2?'lit':PLATE)
   }
   for(let j=0;j<22;j++){
    let a=j*TAU/22;
    shape(g,sin(a)*r,y+cos(a)*r,0,.006,j%3?.007:.014,.007,metal,PLATE,0,0,-a,1);
    if(j%5===1)quartzTip(g,[.88*r*sin(a),y+.88*r*cos(a),0],[1.32*r*sin(a),y+1.32*r*cos(a),0],.018,light)
   }
   quartzTip(g,[0,y-r*.47,0],[0,y+r*.61,0],r*.324,light);
   shape(g,0,y,0,r*.19,r*.29,r*.19,light,'lit',0,0,0,2);
   if(i===1)for(let k=0;k<3;k++){
    let a=TAU*k/3;
    lace(g,[[0,y-.224,0],[.07*cos(a),y-.114,.07*sin(a)],[.071*cos(a),y+.106,.071*sin(a)],[0,y+.289,0]],.007,metal,PLATE,25);
    quartzTip(g,[0,y+.19,0],[0,y+.419,0],.021,light)
   }
  }
 }
}
function headpiece(h,i){
 const [,,,,,c,g,d,gem]=origins[i];
 const crown=(v,w,r,a=0,b=0)=>part(h,hoop(w,43),0,v,-.008,r,r*.929,r*1.28,g,PLATE,PI/2+a,0,b);
 if(i===1||i===2){
  // Tortoiseshell reading lenses, and an astrolabe tiara for the lecturer.
  for(let s of [-1,1]){
   const x=s*.032;
   part(h,hoop(.047,52),x,-.001,-.105,.027,.021,.022,g,PLATE,0,-s*.19);
   lace(h,[[x+s*.027,0,-.098],[s*.071,.004,-.071],[s*.077,.006,.003],[s*.078,-.014,.019]],.00128,brassB);
   rivet(h,[s*.061,.001,-.099],.0026)
  }
  lace(h,[[-.006,0,-.109],[0,.003,-.11],[.006,0,-.109]],.00114,g);
  if(i===2){
   crown(.066,.026,.093,-.11);
   for(let j=-4;j<=4;j++){
    let a=j*.29;
    const spike=(u,v)=>[.096*sin(a+.12*(u-.5)*(1-v)),.059+v*(.021+.047*(1-abs(j)*.211)),.003-.129*cos(a)-.007*sin(PI*u)];
    loft(h,spike,g,PLATE,10,7);fillet(h,t=>spike(t,0),.0022,silverA)
   }
   quartzTip(h,[0,.044,-.124],[0,.094,-.126],.009,gem)
  }
  return
 }
 const cap=(u,v)=>{
  let a=u*TAU,r=sin(v*1.59),q=cos(a),long=i===5?.097:.052;
  return [(.099+(i===5?.026:.004))*r*sin(a),.023+.117*cos(v*1.59)-long*v*v*(1+q)+.006*sin(a*7)*v,
   .014+(.135+.01*cos(a*5)*v)*q*r]
 };
 loft(h,cap,i===0?steelA:c,i===0||i===3?PLATE:QUILT,82,29);
 fillet(h,t=>cap(t,1),.0041,g,PLATE,74,7);
 if(i===0||i===3){
  for(let j=-4;j<=4;j++)fillet(h,t=>cap(j*.069,t),j?.0023:.004,g,PLATE,23);
  for(let j=0;j<24;j++)rivet(h,cap(j/24,.96),.0031,g)
 }
 if(i===0)for(let s of [-1,1]){
  let wing=(u,v)=>{
   const lower=.059-.042*smooth((v-.388)/.341)+.023*v*v;
   return [s*(lower+(.099-lower)*u+.0042*sin(v*PI)),.034-.131*v+.022*u+.018*v*u,.001-.12+.095*u+.036*u*u+.02*v-.009*sin(u*PI)]
  };
  loft(h,wing,0x404046,PLATE,25,13);
  for(let x of [0,.07,.98])fillet(h,t=>wing(x,t),.0021,g);
  for(let j=0;j<7;j++)rivet(h,wing(.116+.773*j/6,.916),.00241,silverA);
  for(let j=0;j<4;j++)fillet(h,t=>wing(.12+t*.864,.617+.076*j-.436*t+.071*sin(PI*t)),.0014,j%2?brassB:g);
  fillet(h,t=>wing(t,.99),.0038,g);
  for(let j=0;j<3;j++){
   const line=t=>cap(.5+s*(.014+j*.023+.207*t),.926-(.59-.083*j)*t);
   fillet(h,line,.00231,j===1?brassB:g,PLATE,23);
   for(let u of [.1,.55,.97])rivet(h,line(u),.002316,g)
  }
  quartzTip(h,[s*.071,.082,.028],[s*.13,.179,.022],.014,gem)
 }
 if(i===0){
  const keel=(u,v)=>[(2*u-1)*(.009+.006*sin(PI*v)),.094-.143*v,-.089-.044*sin(v*1.982)-.009*sin(PI*u)];
  loft(h,keel,steelA,PLATE,14,28);
  for(let x of [.01,.48,.99])fillet(h,t=>keel(x,t),.00216,g);
  for(let j=0;j<4;j++)rivet(h,keel(.49,.14+.173*j),.00271,brassB);
  quartzTip(h,[0,.027,-.143],[0,.086,-.121],.0097,gem)
 }
 if(i===4||i===3){
  const visor=(a,v)=>[(a-.5)*.182,.023-.009*v-.028*(a-.5)**2+.004*sin(PI*v),-.078-.086*v+.168*(a-.5)**2];
  loft(h,visor,d,HIDE,36,9);fillet(h,t=>visor(t,1),.0028,g,PLATE,42);
  for(let s of [0,1])fillet(h,t=>visor(s,t),.002,g,PLATE,17);
  if(i===3){shape(h,0,.05,-.114,.027,.027,.018,gem,'lit',0,0,0,3);part(h,hoop(.16,29),0,.05,-.123,.029,.029,.029,g,PLATE)}
 }
 if(i===5)for(let s of [-1,1]){
  const edge=(u,t)=>[s*(.084+.051*t+.037*sin(u*PI)),.052-.219*t+.016*cos(7*u+2*t),-.103+.214*u+.016*sin(4*t)];
  loft(h,edge,c,QUILT,29,19);fillet(h,t=>edge(.01,t),.003,g,HIDE)
 }
}


// ---- 20-main.js ----
const key='WestlakeSouls.yungu.eclipse.v2';
function newGame(){return {flags:{},fires:{},pages:{},visited:{},roads:{},seen:{},home:'',peace:false,freeMouse:false,confirmExit:true,sensitivity:2,quality:1,time:0,sound:true,rooms:{},rpg:birth(),born:false,version:2}}
let save=newGame();
function readSave(){
 try{const d=JSON.parse(localStorage.getItem(key));if(d?.version===2)save={...newGame(),...d,born:d.born??true}}catch{}
 ensureProgress();recalc(true);detail=save.quality
}
let lastTick=0,lastSave=0,frames=0,dtAvg=.016;
async function boot(){
 const tick=async(title,n)=>{
  $('stage').textContent=title;$('bar').style.width=n+'%';
  await new Promise(resolve=>setTimeout(resolve,23))
 };
 readSave();await tick('正在描摹水环',7);initRender();setTime(save.time);
 const programs=queuePrograms();await loadSurfaces();
 makeRegistry();placeRelics();carveRiver();builtCrossings();await tick('正在打开一号门',18);
 academy();await tick('正在装订失落的书页',32);landscape();
 await tick('正在唤醒四座庭院',47);houses();thresholdCourts();layRoads();terrain();
 await tick('正在接通地下管廊',55);inLayer(under,lowerVault);
 await tick('根须正在穿透石缝',62);random=rng(2812);heartWood();sweepDone();
 await tick('正在点亮长明树',72);bake();sortScenery();decals();createActors();
 await tick('正在凝聚真理余烬',84);setupUI();watchGraphics();streamAt(player.pos,true);titleCamera();
 animatePerson(hero,0);hero.g.visible=hero.shade.visible=false;
 await tick('正在凝成蚀日与倒影',91);await programs.ready;
 visualTick(.016);guardianTick(.016);drawFrame();programs.finish()
 await tick('第一阵风穿过云谷',100);
 $('loading').hidden=true;$('home').hidden=false;phase='title';
 window.loadedYungu=true;lastTick=performance.now();requestAnimationFrame(loop)
}
function titleCamera(){
 cam.position.set(gateX+9.42,3.67,gateZ+42.6);cam.lookAt(gateX-7.441,8.61,gateZ);cam.fov=48;cam.updateProjectionMatrix()
}
function startGame(){
 hideMenus();$('home').hidden=true;$('hud').hidden=false;phase='play';
 save.born=true;protectSession(true);recalc(true);clearArena(true);initSound();returnHome();requestLook();sound('fire');writeSave();lastTick=performance.now()
}
function loop(now){
 if(gpuWaiting){lastTick=now;requestAnimationFrame(loop);return}
 const raw=(now-lastTick)/1000;lastTick=now;const dt=min(.084,max(0,raw));
 dtAvg=dtAvg*.94+min(raw,.2)*.06;
 if(!document.hidden&&inStudio()){
  if(phase==='portrait')tickMirror(dt);else clockTime+=dt;
  frames++;drawStudio()
 }else if(!document.hidden&&['play','title'].includes(phase)){
  clockTime+=dt;frames++;
  if(phase==='play'){
   for(let left=dt;left>.00001;left-=.016)advance(min(.016,left));
   streamAt(player.pos);followCam(dt);updateUI(dt);updateSound(dt);
   if(clockTime-lastSave>3){writeSave();lastSave=clockTime}
  }else{cam.position.x=gateX+9.42+sin(clockTime*.14)*1.09;cam.lookAt(gateX-7.441,8.61,gateZ)}
  visualTick(dt);flash=max(0,flash-dt*1.8);injury=max(0,injury-dt);shake=max(0,shake-dt);
  drawFrame()
 }
 requestAnimationFrame(loop)
}

await boot();