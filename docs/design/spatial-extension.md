# Theatrum Coeleste · 天穹剧场

*An immersive atlas of the physical sciences.*

从观象台抬头，星座指向理论。走近一颗星，读者能翻到一页手稿，再从一行公式追到它所依赖的证明。

**工程状态**　二维、三维和头显入口共享定位编号。桌面端可探索倾斜轨道、旋转证明网络、按所引文献出版年回放星空。网页与头显共用三维房间、书架和拾取坐标。桌面可步行，头显使用坐姿点选换位，仍需真机验收。

**Engineering status**　The atlas passes theory and proposition IDs between views. Desktop supports orbit exploration, a rotatable proof network and publication-year playback. The desktop and headset share room geometry, book bindings and ray targets. Desktop readers can walk. Seated WebXR uses explicit transitions and awaits physical validation.

## 01 · 从星图到场景 / Scene contract

| 层 | 责任 | 边界 |
|---|---|---|
| [sky.json](../../site/sky.json) | 目录导出的理论、来源、命题与关系 | 编号随目录维护。坐标不写回目录 |
| [Atlas.graph](../../site/js/atlas.js) | 有类型的理论邻接表和路径 | 方向、类型取自目录 |
| [AtlasLayout.compute](../../site/js/layout.js) | 在传入对象上计算星位、方向中心、星座轮廓和星尘 | 给定相同内容与顺序，得到相同布局。需要保留原数据时先复制 |
| [AtlasSpatial.create](../../site/js/spatial.js) | 构造节点与关系快照，解析身份，分派操作 | 无 DOM、Canvas、鼠标或头显依赖 |
| [AtlasDesktop3D](../../site/js/desktop-3d.js) | 桌面 Canvas 原型：投影节点与关系、环顾、移动、选星 | 不代表真实物理距离、方向或尺度 |
| [AtlasWebXR](../../site/js/webxr.js) | 检测沉浸式 VR 支持，并在用户操作后请求 WebXR session | 不创建渲染器或场景 |
| [AtlasXRRenderer](../../site/js/xr-renderer.js) | 用 WebGL/XRWebGLLayer 绘制每眼视图和关系，反馈控制器射线落点，处理选星及头显卡片的收起/阅读动作 | 接收 session 和场景快照；不拥有页面文案或目录数据。星点与卡片为实验性表现 |
| [头显预览页](../../site/xr-preview.html) | 使用控制器翻阅目录命题、选例、前置理论，退出后回到二维手稿 | 自动摘要只允许编号精确匹配，且 reviewed 非空、中英文均齐备的讲解。其余内容仅使用目录和明确标记的编辑材料 |
| [二维适配器](../../site/index.html) | 处理二维镜头、手稿、焦点和来源链接 | 保持二维主站的页面行为；不承担 XR 渲染 |

当前通用场景快照依赖 `atlas.js`、`layout.js`、`spatial.js`。桌面原型和 WebXR 预览各自加载适配器；设备层不应在逐帧渲染时重建星位或邻接表。下面的函数接收已解析的目录和一个阅读器。三个回调均接收同一格式的定位记录。

The shared snapshot depends on `atlas.js`, `layout.js` and `spatial.js`. Desktop and WebXR previews load their own adapters; device renderers must not rebuild positions or graph edges on every frame. Pass parsed catalogue data and the reader's handlers. A renderer can also consume just the snapshot with no callbacks.

```js
function makeScene(data, reader) {
  const {stars, graph} = AtlasLayout.compute(structuredClone(data));
  return AtlasSpatial.create({
    stars, graph,
    select: target => reader.select(target),
    focus: target => reader.focus(target),
    open: target => reader.open(target)
  });
}
```

星图初始化完成后可以直接使用已有实例。避免在逐帧渲染中重建布局。

```js
const scene = window.atlasScene;
scene.resolve("QM-02.2");
// {theoryId: "QM-02", propositionId: "QM-02.2",
//  lean: "Coelestis.QuantumFoundations.rayleigh_ritz_attained"}
scene.dispatch("focus", "SS-01");
scene.dispatch("open", "QM-02.2");
```

| 成员 / Member | 约定 / Contract |
|---|---|
| `nodes` | One record per theory · 每个理论一个 `{id,x,y,z,dir,status,mag}`。默认快照原点在盘心，x 向右，y 向下，单位为星盘布局单位。保留显式 z（含 0）。缺省时按方向编号每 11 个一组，取 −300、−150、0、150、300 五层。沉浸模式另见下文。`mag` 是二维目录视图的显示等级；设备渲染器可映射成自己的临时标记。坐标和等级都不含物理空间语义 |
| `edges` | Unique catalogue triples · 去重的 `{from,to,type}`，保留目录方向。类型为 `depends`、`generalizes`、`approximates`、`equivalent` |
| `resolve(key)` | Exact identity · 精确匹配理论编号、有效子命题编号或其已登记的 Lean 声明原名。返回 `{theoryId,propositionId,lean}`。理论级结果后两项为 `null`。未知或歧义键返回 `null` |
| `dispatch(action,key)` | Returns true on invocation · 成功调用处理器返回 `true`。未知操作、缺少处理器或无法唯一定位时返回 `false`，不改变视图 |

**二维行为**　`focus` 只移动镜头，保留当前阅读选择。`select` 在原视角打开手稿。`open` 打开手稿并取景。后两者收到子命题时将焦点移到相应源码链接，读者自行决定是否打开源码。链接参数 `?lang=zh&star=QM-02.2` 也走这条路径。生成链接请用 URLSearchParams 编码键名和值。

**Identity and scope**　Use catalogue IDs for bookmarks. Node coordinates describe the initial chart, independent of pan, drift and camera rotation. Child propositions share the parent star. Only explicit proposition declarations are indexed. Never infer a Lean name from a file path. Rebuild the snapshot when replacing the catalogue or changing the base layout.

### 选星与会话 / Targeting and sessions

桌面与头显调用 `AtlasSpatial.create({stars, graph, immersive:true})`。视点在原点，右手坐标系中 +Y 向上，−Z 为初始朝向，单位为虚拟米。方向中心用黄金角在球面上均布，理论按编号确定角偏移与 2.6–12 米的初始距离。17–40 米的星尘只作远景，不能点选。编号、命题解析与目录边保持不变。角距、半径和亮度均不衡量科学相似性。

桌面通过平移观察远近视差，滚轮与 W/S 前后移动，A/D 侧移，Home 归位。开启减少动态效果后停用随鼠标轻微侧移。头显由设备姿态控制视角，不自动移动。长连线以弧线绕开视点；卡片沿选星方向展开，控制器使用同一平面判定点击。控制器分别记录悬停目标。拾取窗口半角暂定 1.25°，射线到星点的垂距上限为 0.16 米，待真机调校。按偏角正切的平方排序；原目标得分不超过最小值的 1.25 倍时，保留仍在拾取范围内的原目标。直接瞄准另一颗星的中心可以切换。选中环与悬停环分别绘制。

The renderer owns one active attachment. A late reference-space response or frame callback from a previous session cannot replace the current view. Concurrent exit requests share one operation. After an exit failure the user can retry. Reading a card navigates only after a successful exit.

[空间界面译名](../../site/js/spatial-titles.js)只在两个实验页面加载。目录自带的对应语言标题优先，其次按英文标题全字匹配中文译名。新增或改名的条目在补译前显示英文。译名是界面草稿，与科学审核和讲解准入无关。

## 02 · 科学边界 / Scientific fidelity

- 星距、星座轮廓和星尘服务于辨识。两颗星靠近不表示命题相似、相互依赖或同样可靠。
- 目录中 A `depends` B 表示 A 依赖 B。即使读者沿反方向探索，也要保留这条边的原意。
- 主星场只绘制理论边。命题轨道单独读取命题的显式前置关系与编译证明项的直接引用。仅当命题编号、Lean 声明名、理论根和证明快照相符时才展示引用。没有快照时保留空缺。
- 以 QM-02 为例，下界与下界可达性共享一个理论入口，各有自己的编号和源码。仅凭同属一页手稿无法推断两者的证明依赖。
- 沿用[视觉设计规范](visual-design-system.md)的纸张、黄铜与手绘版画。用形状、方向标记和文字辅助颜色编码，提供静止阅读模式。

## 03 · 空间阅读与验收 / Spatial reading and acceptance

| 空间层 | 实现与限制 | 复核路径 |
|---|---|---|
| P0 · 星系 | [轨道投影](../../site/js/desktop-3d.js)使用世界坐标和独立倾角。理论层只按 generalizes 生成带蓝环的特例或极限。命题层按编辑选例生成金色行星。前置关系不会自动变成行星 | 定位 AN-02.2，点行星核对选例。定位 MF-11，选择蓝环行星前往 MF-02。开启静止模式再试 |
| P1 · 证明空间 | [路径与引用](../../site/js/proof-space.js)允许双向遍历，保留原边类型和箭头。路线长度按边计数。编译引用需精确匹配，目录邻边每页 18 条，直接引用每页 35 条，图中标明当前范围与总数，侧栏列出快照中可追踪的引用 | 在 AN-02.2 与 QM-01 间查找路线，再切换到编译引用。逐层打开并返回，检查无快照命题 |
| P2 · 时光星图 | [年代仪](../../site/js/sky-time.js)按 referenceYear 累计显示，跳过长时间空档。这个年份只描述引用文献 | 推进年份时保留仍可见的选择，回退到文献年份之前才清除。打开对话框或切到后台应暂停播放及星图重绘。关闭年代仪恢复全图 |
| P3 · 房间 | [三维场景](../../site/js/gallery.js)和[桌面漫步](../../site/js/gallery-walk.js)按每架 48 卷装订。桌面拖动转身、WASD 移步，头显点选铭牌换位。无 WebGL 时桌面保留平面阅读入口 | 从观象台到藏书阁，切换书架、取书和翻卷。去书房写下本地手记，返回星图。核对二维批注预览，手动追加三维手记后检查原文仍在。三维手记沿用原有键作为旧版数据，并使用共享锁与版本检测保护新写入。头显使用 local-floor 时按首个有效头部姿态校准眼高，需真机复核双眼、射线与舒适度 |

### 基础交互检查

| 阶段 | 现有交互 | 验收 |
|---|---|---|
| P0 · 导航 | 搜索理论、命题、方向，悬停预览，飞向选星，罗盘标示朝向 | 从二维选星，检查三维、头显入口和返回链接的 lang、star。进入头显前可以重新定位，开始后不自动转动视角 |
| P1 · 命题 | 靠近选星或打开命题轨道。编号命题、选例和编译引用分别显示 | AN-02.2 的特例和推论可追到原文件。逐层查看直接引用再返回。仅有陈述的条目不能显示为证明 |
| P2 · 舒适度 | 远景漂移、星光微闪、相邻连线渐亮。静止模式保留手动导航。夜曲按需另开标签 | 检查系统减少动态效果及桌面静止切换。真机检查双眼可读性、控制器命中和舒适度 |
| P3 · 观象台 | 年鉴按最早引用文献出版年分档，未纪年单列。书架按方向分类。手记按理论编号存入本地浏览器 | 切换年代，从书页公式回到选星，切换条目后重开手记。房间不提供账号同步或多人协作 |

**首次原型验收路径**　从独立头显预览页进入坐姿星图，确认射线落点反馈，选一颗星后检查焦点环和按页面语言显示的卡片；点击卡片正文应收起，点击“阅读”应结束 session 并打开同一理论的二维条目。卡片只在理论编号精确匹配且解释 `reviewed` 非空、`zh` 与 `en` 齐全时显示摘要；没有合格记录时省略讲解。再选一条没有 Lean 来源的理论，确认界面不虚构证明入口。自动化测试覆盖渲染器和 session 状态；这些测试尚不能验证真实头显的双眼可读性、射线可用性和舒适度。页面和目录仍可静态发布；沉浸式 WebXR 需要 HTTPS 和兼容的设备/浏览器。没有完成真机验收之前，不标记 P2 完成。

## 04 · 回归检查 / Verification

在仓库根目录运行，使用 Python 3.11 和 Node.js 18 或更新版本。空间测试仅用 Node 内置模块。

```sh
bash scripts/check.sh
node tests/frontend/test_spatial.cjs
node tests/frontend/test_desktop_3d.cjs
node tests/frontend/test_webxr.cjs
node tests/frontend/test_xr_renderer.cjs
node tests/frontend/test_xr_preview.cjs
node tests/frontend/test_stellar_orbits.cjs
node tests/frontend/test_spatial_rooms.cjs
node tests/frontend/test_proof_space.cjs
node tests/frontend/test_sky_time.cjs
node tests/frontend/test_gallery.cjs
python3.11 -m unittest discover -s tests -p test_orbit_sources.py
python3 -m http.server 8731 --bind 127.0.0.1 --directory site
```

打开 `http://127.0.0.1:8731/spatial-3d.html` 查看桌面原型，或 `http://127.0.0.1:8731/xr-preview.html` 检查 WebXR 预览的页面状态。物理头显验收须使用 HTTPS 部署地址和兼容的设备/浏览器。桌面原型是对目录布局的交互式投影，不是按物理距离建立的空间模型；星点相对深度仅服务于视觉分层。WebXR 的自动化 mock 不替代设备验收。

打开[中文命题直达链接](http://127.0.0.1:8731/?lang=zh&star=QM-02.2)，确认手稿定位到第二条命题，点击后可读对应的 Lean 声明。再打开[英文理论页](http://127.0.0.1:8731/?lang=en&star=SS-01)，验证缩放、旋转、搜索与退出。检查桌面和窄屏的控制台错误。直接双击 HTML 文件无法可靠加载目录。
