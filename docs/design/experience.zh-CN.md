# Atlas Coelestis · 阅读体验

[English](experience.md) · 简体中文

这里介绍读者如何发现理论、到哪里寻找熟悉的工具，以及如何在三维视图与头显中探索星图。

<a id="discovery"></a>
## 探索

Atlas 邀请读者先将已知理论当作问题思考，再打开证明。现有四个空间仍是入口。目前 Atlas 是已知理论及其形式化的数据库，长期目标还包括容纳新证明与经审核的贡献。

### 设计承诺

- 随时可以主动查看答案。提示逐步展开，不设积分或排名。
- 科学主张、假设、反例和 Lean 声明均须有明确可追溯证据；未记录的情况保持未知。
- “Atlas 尚未形式化”“调查尚未找到”和“开放研究问题”彼此不同。目录条目未完成不证明问题尚未解决。
- 私人笔记和猜想默认留在本地，支持导出导入，说明浏览器存储可能被清除，不暗中发布。
- 读者提出的路线是个人推理；目录边与 Lean 依赖含义不同，分别需要证据。
- 延续现有手稿、星图与书房设计，支持键盘、屏幕阅读器、小屏和减少动态效果。

### 四个房间

星图可展示未完成的形式化，让读者将自己的联系与已记录关系对照。年鉴可先给出有历史来源的问题，再展示后来的解决。藏书阁容纳手稿、提示、来源与假设实验。书房容纳私人思考、反例、失败证明和修订。

<a id="finding-a-familiar-tool"></a>
## 熟悉的工具去了哪里？

[中文 README](../../README.zh-CN.md) · [英文 README](../../README.md) · [访客导览](../../site/README.md#guide)

点弦月进入观象台，输入熟悉的工具名，按 Enter 直达。精确名称优先于描述中的词。例如 **Genealogy** 打开双星对读的分析页，**Quid Si** 打开数学实验室的假设控件。理论请用星图搜索。

### 五项变化

| 原名 | 现在的位置 | 保留的内容 |
|---|---|---|
| The Stargazer’s Study | 私人书房（[中文截图](../assets/study-zh.jpg) · [英文截图](../assets/study-en.jpg)） | 十件物品同在一张桌上，可直接点击；文字索引、最近阅读与个人路线在下方。 |
| Genealogy | 双星对读 → 知识血缘（[中文截图](../assets/pair-zh.jpg) · [英文截图](../assets/pair-en.jpg)） | 两个页签共享一对理论和一条目录路线，切换不丢失选定理论、路线及展开来源。 |
| Quid Si | 藏书阁 → 浑天仪 → 数学实验室 | 选择条件并记录预测，或直接揭示结果。核对案例使用固定输入、演算和 Lean 陈述链接；返回实验室仍可调原模型。 |
| Dark stars | 藏书阁 → 知识疆界，或标为待形式化的手稿 | 查看目录状态、证据和起点；开放问题主张须另有文献证据。 |
| Sands of time | 年鉴 → 按年播放（[中文截图](../assets/river-zh.jpg) · [英文截图](../assets/river-en.jpg)） | 图表按实际年份间隔排布，播放为每个有记录的年份分配相同时间。 |
| Two chronologies, Editions | 年鉴 → 项目历史（[中文截图](../assets/history-zh.jpg) · [英文截图](../assets/history-en.jpg)） | 同窗比较年份与版次，切换页签保留条目和版本；仍可投影版次和导出 SVG。 |

### 短途游览

1. 在双星对读比较 `CB-01` 与 `MF-02`，切到知识血缘，找到共同前提 `QM-02`。
2. 打开 `QM-02` 手稿，试验角设为 45°，切到假设的边界，查看撤去 Hermitian 条件的例子。
3. 从手稿进入书房，用羽毛笔保存问题；用地球仪打开年鉴，将所引来源与项目记录对照。

### 为什么保留不同视图？

| 工具 | 区别 |
|---|---|
| 理论涟漪 / 证明的内部星空 | 人工依赖与编译 Lean 引用回答不同问题。 |
| 知识疆界 / 未明之地 | 前者看未完成的下游理论，后者看前提覆盖；两者都不预测证明难度。 |
| Chronos / 双重纪年 | 出版年份筛选星点，Atlas 修订历史记录何时收录；二者是不同记录。 |
| 寻径 / 私人星图 | 前者计算最短路径，后者是读者编排的阅读顺序；阅读顺序可有意偏离最短路径。 |

<a id="theatrum-coeleste"></a>
## 天穹剧场 · Theatrum Coeleste

*沉浸式物质科学图谱。*

从观象台仰望，星座指向理论。走近一颗星，可打开手稿，沿公式中的一行追溯其所依赖的证明。

**工程状态**　二维、三维与头显入口共享理论和命题编号。桌面支持倾斜轨道、可旋转证明网络，以及按所引来源出版年份播放星图。网页和头显共享三维房间几何、书架及射线目标。桌面可步行；坐姿 WebXR 采用明确的指向选择换位，仍待真机验收。

### 01 · 场景契约

| 层 | 职责 | 边界 |
|---|---|---|
| [sky.json](../../site/sky.json) | 从目录导出的理论、来源、命题与关系 | 编号在目录维护，坐标不回写目录。 |
| [Atlas.graph](../../site/js/atlas.js) | 类型化理论邻接表与路径 | 方向和类型来自目录。 |
| [AtlasLayout.compute](../../site/js/layout.js) | 在传入对象上计算星位、方向中心、星座轮廓和尘埃 | 相同内容与顺序给出相同布局；需保留原数据时先复制。 |
| [AtlasSpatial.create](../../site/js/spatial.js) | 建立节点与关系快照、解析身份、分派操作 | 不依赖 DOM、Canvas、鼠标或头显。 |
| [AtlasDesktop3D](../../site/js/desktop-3d.js) | 桌面 Canvas 原型，投影节点关系、环顾、移动和选星 | 不代表真实物理距离、方向或尺度。 |
| [AtlasWebXR](../../site/js/webxr.js) | 检测沉浸 VR 支持，在用户操作后请求 WebXR 会话 | 不创建渲染器或场景。 |
| [AtlasXRRenderer](../../site/js/xr-renderer.js) | 用 WebGL/XRWebGLLayer 绘制双眼视图与关系、控制器命中点，处理选星及头显卡片关闭/阅读 | 接收会话和场景快照，不拥有页面文案或目录数据；星点卡片是实验展示。 |
| [头显预览页](../../site/xr-preview.html) | 控制器浏览目录命题、例子和前提理论，退出后返回二维手稿 | 只有编号精确匹配、`reviewed` 非空且中英文本齐全的讲解可生成摘要；其余只用目录和明确标示的编辑材料。 |
| [二维适配器](../../site/index.html) | 二维相机、手稿、焦点与源码链接 | 保留主站二维行为，不做 XR 渲染。 |

共享快照依赖 `atlas.js`、`layout.js` 和 `spatial.js`。桌面与 WebXR 各加载适配器；设备渲染器不得逐帧重建位置或图边。下列函数接收已解析目录和阅读器，三个回调接收同格式目标记录。渲染器也可不设回调，只消费快照。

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

星图初始化后可直接使用已有实例，避免逐帧重建布局。

```js
const scene = window.atlasScene;
scene.resolve("QM-02.2");
// {theoryId: "QM-02", propositionId: "QM-02.2",
//  lean: "Coelestis.QuantumFoundations.rayleigh_ritz_attained"}
scene.dispatch("focus", "SS-01");
scene.dispatch("open", "QM-02.2");
```

| 成员 | 契约 |
|---|---|
| `nodes` | 每个理论一个 `{id,x,y,z,dir,status,mag}`。默认原点在星盘中心，x 向右、y 向下，单位为布局单位。显式 z（含 0）保留；缺失时按方向编号每 11 个一组，放入 −300、−150、0、150、300 五层。沉浸模式见下文。`mag` 是二维目录的显示层级，设备可映射为临时标记。坐标与层级均无物理空间含义。 |
| `edges` | 唯一 `{from,to,type}` 目录三元组，保留目录方向；类型为 `depends`、`generalizes`、`approximates`、`equivalent`。 |
| `resolve(key)` | 精确匹配理论编号、有效子命题编号或已登记原始 Lean 声明名，返回 `{theoryId,propositionId,lean}`。理论级结果后两项为 `null`；未知或歧义键返回 `null`。 |
| `dispatch(action,key)` | 调用处理器则返回 `true`；未知操作、缺少处理器或不能唯一解析的键返回 `false`，不改变视图。 |

**二维行为**　`focus` 只移动相机，保留阅读选择；`select` 从当前视点打开手稿；`open` 打开手稿并取景星点。后两者收到子命题时，将焦点移到对应源码链接，是否打开由读者决定。`?lang=zh&star=QM-02.2` 采用相同行为，生成链接时用 URLSearchParams 编码键值。

**身份与范围**　书签使用目录编号。节点坐标描述初始星盘，与平移、漂移或相机旋转无关。子命题共享父星，只索引明确登记的命题声明，不从文件路径推断 Lean 名。更换目录或基础布局后重建快照。

#### 目标选择与会话

桌面与头显调用 `AtlasSpatial.create({stars, graph, immersive:true})`。视点在原点，右手坐标系，+Y 向上、−Z 为初始朝向，单位为虚拟米。方向中心按黄金角分布于球面；各理论按编号得到角偏移和 2.6–12 m 初始距离。17–40 m 的尘埃仅作背景，不可选。编号、命题解析与目录边不变；角距离、半径和亮度不衡量科学相似性。

桌面移动产生远近视差，滚轮及 W/S 前后移动，A/D 侧移，Home 归位。减少动态效果会关闭跟随鼠标的轻微侧漂。头显视图跟随设备姿态，不自动移动。长关系线绕视点成弧；卡片沿选中星方向展开，控制器在同一平面检测点击。每只控制器独立记录悬停目标。临时拾取半角为 1.25°，射线到星的垂距最多 0.16 m，仍待真机调优。候选按偏角正切平方排序；旧目标仍在范围内且分数不超过最小值的 1.25 倍时保留。直指另一星中心则切换，选择环与悬停环分别绘制。

渲染器只持有一个有效附着。旧会话迟到的参考空间响应或帧回调不能覆盖当前视图。并发退出请求共享一次操作，退出失败可重试，只有成功退出后才按卡片跳转阅读。

[空间界面标题翻译](../../site/js/spatial-titles.js)仅在两个实验页面加载。目录的匹配语言标题优先，否则按英文原题精确匹配中文译名。新条目或改名条目在补译前显示英文。译名只是界面草稿，与科学审核或讲解准入无关。

### 02 · 科学忠实性

- 星距、轮廓与尘埃便于识别，邻近不表示命题相似、互相依赖或同样可靠。
- 目录 A `depends` B 表示 A 依赖 B，读者反向探索时仍保留此含义。
- 主星场只画理论边；命题轨道另读明确命题前提和编译证明项直接引用。只有命题编号、Lean 名称、理论根与证明快照一致时显示引用；无快照则留空。
- 例如 QM-02 的下界和下界可达性同属一个理论，但各有编号和来源；同一手稿页不表示证明依赖。
- 遵循[视觉设计系统](visual-design-system.md)的纸张、黄铜、手绘雕版风格，以形状、方向标记和文字辅助颜色编码，并提供静态阅读。

### 03 · 空间阅读与验收

| 空间层 | 实现与限制 | 核验路线 |
|---|---|---|
| 行星系 | [轨道投影](../../site/js/desktop-3d.js)用世界坐标与独立倾角。理论层只有 `generalizes` 产生蓝环特例或极限；命题层编辑例子产生金色行星。前提不会自动变成行星。 | 定位 AN-02.2，点行星核对例子；定位 MF-11，选蓝环行星到 MF-02；静态模式重复。 |
| 证明空间 | [路径与引用](../../site/js/proof-space.js)允许双向遍历，保留边类型和箭头，路线长度按边数。编译引用要求精确匹配；目录邻居每页 18 个、直接引用每页 35 个；图示范围与总数，侧栏列出快照可追溯引用。 | 找 AN-02.2 到 QM-01 路线，再切编译引用，逐层打开返回，核对无快照命题。 |
| 时光星图 | [计时器](../../site/js/sky-time.js)按 referenceYear 累积显示，跳过长空档；年份只描述所引来源。 | 年份前进时保留仍可见选择，只在回退早于其来源年时清除。开对话框或退后台应暂停播放与重绘，关闭计时器恢复全图。 |
| 房间 | [三维场景](../../site/js/gallery.js)与[桌面步行](../../site/js/gallery-walk.js)每架绑定 48 卷。桌面拖动转向、WASD 行走；头显选铭牌换位。无 WebGL 时保留平面阅读入口。 | 观象台到藏书阁，换书架、取书、翻页；去书房写本地笔记再回星图。核对二维批注预览，手动追加三维手记后原文仍在。三维笔记保留旧键数据，以共享锁和版本检查保护新写入。头显 local-floor 模式按首次有效头部姿态校准眼高；双眼视图、射线和舒适度须真机审阅。 |

沉浸式 WebXR 需要 HTTPS 和兼容的浏览器及设备。双眼可读性、射线选择和舒适度仍须在头显上验证。

### 04 · 核验

在仓库根目录使用 Python 3.11 和 Node.js 18 或以上。空间测试只用 Node 内置模块。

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

打开 `http://127.0.0.1:8731/spatial-3d.html` 检查桌面原型，或 `http://127.0.0.1:8731/xr-preview.html` 检查 WebXR 页面状态。真机核验需 HTTPS 部署及兼容设备、浏览器。桌面原型是目录布局的交互投影，不是按物理距离建立的空间模型；相对深度只作视觉分层，自动 WebXR 模拟不能代替设备核验。

打开[中文命题链接](http://127.0.0.1:8731/?lang=zh&star=QM-02.2)，确认手稿定位第二命题，点击后显示相应 Lean 声明。再打开[英文理论页](http://127.0.0.1:8731/?lang=en&star=SS-01)，检查缩放、旋转、搜索与退出，在桌面及窄屏检查控制台错误。双击直接打开 HTML 无法可靠加载目录。
