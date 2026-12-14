# Theatrum Coeleste · 天穹剧场

*An immersive atlas of the physical sciences.*

从观象台抬头，星座指向理论。走近一颗星，读者能翻到一页手稿，再从一行公式追到它所依赖的证明。

**工程状态**　P0 已接入设备无关的场景快照；P1 是独立的桌面 3D 低保真原型 [`site/spatial-3d.html`](../../site/spatial-3d.html)，将目录星点及关系投影到环绕观察者的三维空间，可环顾、移动和选星。它不是科学空间尺度，也不替代二维主站。另有独立的 [WebXR 头显预览页](../../site/xr-preview.html)：使用 WebGL/XRWebGLLayer 绘制临时星场，显示控制器射线及落点；选中星点后出现焦点环和一张按页面语言显示的头显卡片。点击卡片正文可收起，点击“阅读”会结束 XR 会话并打开同一理论的二维条目。当前卡片显示目录元数据；只有精确匹配 `explain.json` 中 `reviewed` 非空且中英文齐全的讲解时才会附上摘要。目前没有符合条件的记录，故不显示科学摘要，也不由模型临时生成。预览不接入稳定版导航，自动化测试已通过，但尚未在真实头显上验证。天穹剧场是扩展的工作名。

**Engineering status**　P0 provides a device-independent scene snapshot. P1 is a separate, low-fidelity desktop 3D prototype at [`site/spatial-3d.html`](../../site/spatial-3d.html). It projects a shared 360° star field onto Canvas and supports looking around, moving and selecting stars. It is not a scientific spatial scale and does not replace the 2D atlas. A separate [WebXR headset preview](../../site/xr-preview.html) renders a provisional star field with WebGL/XRWebGLLayer and shows a controller ray with an endpoint marker. Selecting a star adds a focus ring and shows a short card in the page language. The card body closes it; its “Read” area ends the XR session and opens the same theory in the 2D atlas. The card shows catalogue metadata; an explanation is included only when the exact theory-ID match in `explain.json` has a non-empty `reviewed` field and both `zh` and `en` text. No current record meets that condition, so no scientific summary is shown and none is generated on the fly. The preview is not linked from stable navigation. Automated tests pass, but physical-headset validation remains pending. Walkable rooms remain a proposal.

## 01 · 从星图到场景 / Scene contract

| 层 | 责任 | 边界 |
|---|---|---|
| [sky.json](../../site/sky.json) | 目录导出的理论、来源、命题与关系 | 编号随目录维护。坐标不写回目录 |
| [Atlas.graph](../../site/js/atlas.js) | 有类型的理论邻接表和路径 | 方向、类型取自目录 |
| [AtlasLayout.compute](../../site/js/layout.js) | 在传入对象上计算星位、方向中心、星座轮廓和星尘 | 给定相同内容与顺序，得到相同布局。需要保留原数据时先复制 |
| [AtlasSpatial.create](../../site/js/spatial.js) | 构造节点与关系快照，解析身份，分派操作 | 无 DOM、Canvas、鼠标或头显依赖 |
| [AtlasDesktop3D](../../site/js/desktop-3d.js) | 桌面 Canvas 原型：投影节点与关系、环顾、移动、选星 | 低保真辨识原型；不代表真实物理距离、方向或尺度 |
| [AtlasWebXR](../../site/js/webxr.js) | 检测沉浸式 VR 支持，并在用户操作后请求 WebXR session | 不创建渲染器或场景 |
| [AtlasXRRenderer](../../site/js/xr-renderer.js) | 用 WebGL/XRWebGLLayer 绘制每眼视图和关系，反馈控制器射线落点，处理选星及头显卡片的收起/阅读动作 | 接收 session 和场景快照；不拥有页面文案或目录数据。星点与卡片为实验性表现 |
| [独立头显预览页](../../site/xr-preview.html) | 串接场景、WebXR session、焦点环、按页面语言显示的卡片、讲解筛选和二维条目跳转 | 仅从实验页进入；不向稳定版二维导航添加入口。卡片只使用精确匹配且经审核的双语解释；当前无符合记录，因此仅有目录元数据 |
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
- P0 只导出理论边。未来「走进证明」应分层展示命题的人工前置关系和编译后提取的 Lean 引用，分别提供证据来源。缺少数据的层保持空白，禁止从父条目复制关系或审核状态。
- 以 QM-02 为例，下界与下界可达性共享一个理论入口，各有自己的编号和源码。仅凭同属一页手稿无法推断两者的证明依赖。
- 沿用[视觉设计规范](visual-design-system.md)的纸张、黄铜与手绘版画。用形状、方向标记和文字辅助颜色编码，提供静止阅读模式。

## 03 · 下一阶段 / Delivery plan

| 阶段 | 实施范围 | 进入下一阶段前的验证 |
|---|---|---|
| P1 · Desktop 3D | 独立 Canvas 原型先验证可环顾、可移动、可选星的空间阅读；当前不引入 Three.js，不向二维首屏加载三维资源 | `node tests/frontend/test_desktop_3d.cjs`；桌面浏览器检查拖动、缩放、选星、键盘可达性与 2D 回退。再决定是否需要 WebGL 和正式美术 |
| P2 · WebXR | **已实现**隔离的坐姿星图预览：复用 `AtlasSpatial` 快照，WebGL/XR renderer 负责每眼视图和帧循环，`AtlasWebXR` 负责 session 申请与结束。控制器射线显示落点，触发选择后出现焦点环和按页面语言显示的头显卡片。点击卡片正文收起；点击“阅读”会结束 XR 并跳转同一条二维理论条目。卡片显示目录元数据；仅当 `explain.json` 中精确匹配的理论编号对应 `reviewed` 非空且中英文齐全的记录时，才附上短篇讲解。当前没有符合条件的解释，所以摘要为空、不展示；不做模糊匹配或模型临时生成。暂不做自由行走、房间、多人或正式星点美术。 | **仍待真机验收**。在 HTTPS 设备浏览器上逐项检查：①不支持 WebXR 时给出说明并保留桌面/二维回退；②拒绝授权后仍可继续浏览；③由明确按钮手势进入；④射线落点、选择焦点环与目录编号一致；⑤卡片按页面语言显示，正文能收起，阅读动作能结束 session 并打开匹配的二维条目；⑥正常退出、浏览器中断、重新进入均会清理并恢复帧循环；⑦检查双眼文字可读性、星点可辨、视角舒适与持续运行稳定性。记录头显型号、浏览器版本和观察结果。模拟器/桌面 mock 只算开发检查，不替代真机验收 |
| P3 · Rooms | 观象台连接天穹星图、星河年鉴、藏书阁和私人书房。先验证一张书桌、一册手稿和一条返回星图的路径 | 四空间共享同一定位记录。年鉴区分发表与入库时间。私人笔记默认留在本地。多人协作另立工程评审 |

**首次原型验收路径**　从独立头显预览页进入坐姿星图，确认射线落点反馈，选一颗星后检查焦点环和按页面语言显示的卡片；点击卡片正文应收起，点击“阅读”应结束 session 并打开同一理论的二维条目。卡片只在理论编号精确匹配且解释 `reviewed` 非空、`zh` 与 `en` 齐全时显示摘要；当前没有这样的解释记录，应只看到目录元数据。再选一条没有 Lean 来源的理论，确认界面不虚构证明入口。自动化测试覆盖渲染器和 session 状态；这些测试尚不能验证真实头显的双眼可读性、射线可用性和舒适度。页面和目录仍可静态发布；沉浸式 WebXR 需要 HTTPS 和兼容的设备/浏览器。没有完成真机验收之前，不标记 P2 完成。

## 04 · 回归检查 / Verification

在仓库根目录运行，使用 Python 3.11 和 Node.js 18 或更新版本。空间测试仅用 Node 内置模块。

```sh
bash scripts/check.sh
node tests/frontend/test_spatial.cjs
node tests/frontend/test_desktop_3d.cjs
node tests/frontend/test_webxr.cjs
node tests/frontend/test_xr_renderer.cjs
node tests/frontend/test_xr_preview.cjs
python3 -m http.server 8731 --bind 127.0.0.1 --directory site
```

打开 `http://127.0.0.1:8731/spatial-3d.html` 查看桌面原型，或 `http://127.0.0.1:8731/xr-preview.html` 检查 WebXR 预览的页面状态。物理头显验收须使用 HTTPS 部署地址和兼容的设备/浏览器。桌面原型是对目录布局的交互式投影，不是按物理距离建立的空间模型；星点相对深度仅服务于视觉分层。WebXR 的自动化 mock 不替代设备验收。

打开[中文命题直达链接](http://127.0.0.1:8731/?lang=zh&star=QM-02.2)，确认手稿定位到第二条命题，点击后可读对应的 Lean 声明。再打开[英文理论页](http://127.0.0.1:8731/?lang=en&star=SS-01)，验证缩放、旋转、搜索与退出。检查桌面和窄屏的控制台错误。直接双击 HTML 文件无法可靠加载目录。
