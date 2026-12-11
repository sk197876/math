> Deferred by the user. This is a frozen recovery plan,
> not the active task. Continue with 3.2.41; resume Kneser only when requested.
> Later simplifications below supersede the earlier proposed proof routes.

# Required second counterexample — Kneser1955 Satz5, pp386–387

Whole40 is NOT complete without this. FirstCantorpart support36 compiled;
wholefirst-existence wrapper37 currentlychecking. No40registered edits. Primarylocalpublishedpaper read.

Goal: actualcompact S⊂R3, countableunionof(non-degenerate)closedtriangles,
finite H2(S), commonM2(S)=infinity, and an actual orthogonal projection
mapsS homeomorphicallyontoa square. Needall-small-radius lowerinfinity,
notjustsubsequence. Keeporiginalset; don'treplacecountabletrianglesby
merecountablerectifiability. Noassumedgraph/tube/area/constructionlaws
withoutexistenceproof. Independentlawsfirst, choiceslocal, opaqueinterfaces.

## Convenient fully dyadic implementation of the printed construction

Use j=k+3, k:nat (discardingafiniteprefix). h_j=2^-j, r_j=2^-4j.
Planarblocks E_j=[3h_j,4h_j]^2 insideunit square. These are closed,
pairwisedisjointwithpositivegaps; accumulateonlyatorigin. Side andheight
h_j agreewithKneser; theindexshiftisjustconvenient.
PlaceL_j×L_j gridcentres inE_j, L_j=2^(3j+4), cellswidthh_j/L_j=r_j/16.
Centersmidcell, soeachbasepointiswithin<r_j/8 ofsomecenter (sqrt2 bound).
N_j=L_j²=2^(6j+8). Aroundeachcenterp putclosedaxis-alignedsquarebase
halfwidth δ_j=2^-(10j+20), muchsmallerthanquartergridcell. Thusbasesare
closeddisjoint and strictlyinsideE_j. Allendpointsdyadic, allnumericdata
finiteatfixedlevel. Needproveinteger/fieldboundsfromexistingdyadiclaws.

Pyramidheight h_j. Scalargraphbump onR2:
  phi_(j,i,k)(x)=h_j*max(0,1-max(abs(x1-p1),abs(x2-p2))/δ_j).
Itiscontinuousbyelementaryscalarmax/abs/coordinatefacts; 0<=phi<=h_j;
positiveexactlyinopenbase; zeroonboundaryandoutside; topvalueh_j.
Fouractualclosedside-trianglesarethegraphonfourmax-coordinatewedges.
Useindependentpyramidgraphlawsandprovewitnessexistence; don'texporta
chosenconstruction. Finalf canstayexistential soallpointwisechoiceslocal.

Specifyf by: oneactualbumpvalueoneachclosedbase; zerooutsideallopenbases.
Closedbasesdisjoint, boundaryvalueszero, sochoiceexistsuniquely. Existing
DisjointFunctionGluingUP/Sealed mighthelp, orlocalclassicalpointwisechoice.
DoNOTdefineglobalchosenf. Provecontinuityfromlaws, notbyconstruction:
- atorigin, anyactivelevelpointxhasx1>=3h_j, so0<=f(x)<=h_j<=norm(x)/3.
  Thisgivesdirectcontinuityat0 withf0=0, noinfiniteserieslimitneeded.
- offorigin, onlyfinitelymanyE_jmeetasmallneighbourhood (alllateE_jnear0).
  Their finitelymanypyramidbumps sumtogivenfthere, hencecontinuous.
Thenactualgraph S overunitclosedbaseiscompactbycontinuousimage. Projection
ontoactualbaseisbijectivecontinuous; inversegraphmapcontinuous, hence
homeomorphism. Choosecoordinateconventionfromexistingorthogonalblock
projection; last-blocksourceconventioncanbeusedbyputtingheightfirst,
orfirsttwo-coordinateprojectioncanbeprovedO_star. Don'tassumeprojection.

## Actual tube block inclusion

Forany z=(x,y,t) in E_j×[0,h_j], choosegridcentre p near(x,y).
The side segment fromapex(p,h_j) to base-edge midpoint(p+(δ_j,0),0)
isinsidethegraph. Atheightt its horizontaloffsetfromp is
δ_j*(1-t/h_j)<=δ_j. Thus distance(z,S)<r_j/8+δ_j<r_j.
Proveactualmetriccoordinates/fibres, usingEuclideanblockjoinorE3coordinates.
Consequently E_j×[0,h_j]⊂actualtube(S,r_j), withactualLebesguemassh_j³.
Normalizebyalpha1*r_j=2r_j:
  rho2(S,r_j)>=2^(j-1).
Allradii: r_(j+1)=r_j/16. Forr_(j+1)<=r<=r_j, useactualtubevolumemonotone
andthealreadyprovedcodimension_one_tube_radius_comparison C=16 toobtain
rho(S,r)>=rho(S,r_(j+1))/16, henceforallfiniteb∀sufficientlysmallr rho>=b.
Usepositive_radius_lower_infinite_from_eventual_bounds, thenorderedlimits
giveupper∞andactualpartialcommongraph∞. NOsubsequenceliminfshortcut.

## Finite actual Hausdorff area

Fourlateraltrianglesperpyramid. Needsharpbound O(δ_j*h_j), notthecrude
Lipschitz² estimateO(h_j²), whichwoulddivergeafterN_jpieces.
UseactualaffineR2->R3 parammapofunittriangle, actual2-Jacobian/exterior
Gram/determinantarea formula3.2.3. Baseedge2δ_j andslantedside<=h_j+2δ_j
implyactualtrianglearea<=const*δ_j*h_j sinceδ_j<=h_j.
ThenN_j*δ_j*h_j=2^(-5j-12), summable. SourcebaseflatgraphpartH2<=1
independentlyofanyoverlapinitslatertriangulation. ThusH2S finite bytrue
countablesubadditivity, notsumofcrudeh² bounds.

Existing [EuclideanSimplexVolume.v](../../../theories/EuclideanSimplexVolume.v) exposesis_convex_hull, convex_combinations,
standard_simplex andactualsame-dimensionalsimplexvolume. OtherConvexHull
interfacesmayalreadyhavecanonicalhull; inspectbeforeaddinganything.
Defineis_triangleS byexistenceofthreeverticesandindependentconvexhulllaws;
parametrizationservescompactness/existence/areaproof. Prefernondegenerate
triangles, asordinarysourceclaim; supportsandh_j>0dischargeit. Nochosen
trianglesglobal, noimportofprivatehullconstruction.

## Exact countable union of triangles — important remaining obligation

Pyramidfacesarealreadycountablefinitefamilies. BasezeroportionK isunitbase
minusunionopenpyramidbases. NeedcoverK bycountablymanyactualzero flat
triangles, notjustsaycountablyrectifiable.
Allbasesaredyadicsquares, locallyfiniteoff0. Anyzero pointx!=0:
- ifoutsideallclosedbases, smallopenzero neighbourhood admitsaclosed
  dyadicgridcellcontainingx, stayinginunitbaseandzero region.
- ifononebaseboundary, usefinegridalignedwiththatdyadicboundary and
  takeanadjacentcellontheoutsideside. Otherclosedbaseshavepositive
  localgap; sufficientlyfinecellremainszero. Uniquenessfromdisjointbases.
FiniteearlylevelspluslateE_jnear0proveappropriateuniformlocalgap.
Thusclosedzero dyadicgridcellscoverKexceptpossibly0. Eachcellisunionof
twoclosedtriangles (diagonalsimplexsplit). Countablyallfinitelevels/cells.
OriginiscoveredbyoneFIXEDnondegenerateflatzerotriangleabove y=2x inside
unitsquare, vertices(0,0),(0,1),(1/2,1). AllE_jhavey/x<=4/3, so this
triangle iszero. Itcanalsohelpouterboundarycoverage. Handleunitboundary
byaligneddyadiccellswithone-sidedchoiceinsideunitbase.
Thisrequiresactualdyadiccell/orientationlemma; don'tomitpoints onbase
boundaries, outerunitboundaryoraccumulationpoint.

Alternative explicitfiniteannular/dyadicpartitionwouldalso work, butmust
retainsourceexactcountabletriangleunion andfiniteactualarea.

## Future regression and release

Tests: subcriticalm1/4 trueCantorE hasH1=lower0,upper∞, so weakfinite
(H1,1)rectifiable butnotgenuinely1rectifiable byreleased3.2.39. Critical
mhalf withnonunitc2 checkscoefficienttransport,0<lower<∞,upper∞,common
partialcontentundefined. KneseractualS hasfiniteH2,common∞andunit-square
homeomorphicprojection, thuscannotbegenuinely2rectifiable by3.2.39.
Thesearewhole-counterexampleconsequences, notimplementation-mirroringtests.
## Area-proof simplification, 2 Nov: anisotropic source rectangle

A uniform Lipschitz bound IS sufficient if the source parameters retain
physical horizontal/vertical scales, rather than mapping the unit triangle.
For one face use (t,s) with 0<=t<=h and |s|<=delta*t/h, and map
(t,s) |-> (h-t, p_x+(delta/h)*t, p_y+s), height FIRST.
This map is Lipschitz at most 2 if delta<=h, while its triangular source
lies in [0,h]x[-delta,delta], of actual H2 mass 2*delta*h.
Thus the existing Lipschitz Hausdorff transport gives face area <=8*delta*h;
no exact Jacobian/exterior calculation is needed. Other faces use coordinate
signs/permutation, also bounded by 2. This gives the required summable sharp
order delta*h, without the INVALID isotropic unit-triangle Lip^2*h^2 bound.
Still prove actual triangle identity, nondegeneracy and original graph
membership. This may substantially reduce the Kneser dependency count.

## Further simplification: uniform height limit and explicit base tiling

The actual disjoint gluing of continuous level functions g_j, zero outside
Q_j and bounded by h_j, is uniformly approximated by the finite prefixes:
  |f(x)-sum_(j<N) g_j(x)| <= h_N.
The original h_N tend to zero. Thus continuity follows globally by the
three-epsilon uniform-limit proof, INCLUDING origin, without a separate
local-finiteness/off-origin argument. No new continuity premise is added.
Current generic tail/continuity modules are in /tmp and checking.

Exact triangle union can avoid the difficult arbitrary dyadic-zero-cell
local lemma, and does NOT need delta to be dyadic:
- Q_j=[3h_j,4h_j]^2, h_(j+1)=h_j/2.
- The shell [0,4h_j]^2 minus the OPEN inner [0,2h_j]^2 is tiled by the
  4x4 h_j-grid cells except the lower 2x2 cells. Remove the upper-right
  cell Q_j; the other 11 closed cells have zero height (boundaries remain).
  Future squares lie inside the inner square; earlier squares lie beyond
  the outer square. Countably these shells cover all nonzero points
  inside [0,1/2]^2 outside the parent squares. The outside of [0,1/2]^2
  in the unit base is covered by three closed half-unit cells, zero height.
- In EACH finite dense-grid cell, the central pyramid base is strictly
  inside the cell. Its complement of the OPEN base is exactly covered by
  four CLOSED rectangles: left/right full-height strips and bottom/top
  strips between the central left/right endpoints. Strict delta<w/2
  makes all four rectangles nondegenerate. Every such flat rectangle
  splits into TWO true triangles. Cell boundaries and base boundaries
  are explicitly included, and no other pyramid reaches the cell edge.
- Over each base the four actual lateral triangles cover the graph.
- Origin is on the fixed nondegenerate zero triangle with vertices
  (0,0),(0,1),(1/2,1), lying above y=2x; each active parent square has
  y<=4h<6h<=2x. This fixed triangle also lies in the unit base.
This yields an EXPLICIT countable union from finite per-level families,
without an open-set triangulation theorem or dyadic endpoint alignment.
All set-cover and graph-membership assertions still need checked proofs.

## Abstract small base widths after explicit tiling simplification

Since flat-cell complements decompose into four actual rectangles, delta
need NOT be dyadic. Prefer independent small-base laws and prove local
existence, directly following Kneser's 'small enough' choice:
L>0, h>0, r>0; choose delta>0 satisfying
  delta<=h/4, delta<=r/4, delta<=h/(4L), 72*L^2*delta<=1.
A local witness is the minimum of those three positive cutoffs and
1/(72L^2). All entries positive; no globally chosen minimum or width
is exported. Consequences: 2delta<h/L, delta<h, delta<r; all pyramid
bases are strict inside cells and disjoint, and FOUR face bounds give
  4*L^2*18*delta*h <= h.
Thus total lateral area is <=sum_j h_j <=1/4. The flat base contribution
is <=1 (actual subset, independent of potentially overlapping triangle
cover), so an explicit finite overall bound <=5/4 is available.
No need the earlier explicit formula delta=2^(-10j-20), nor exact sharp
summation of those exponents. Heights and tube radii stay genuinely
dyadic and r=h^4; dense grid L=2^(3j+4), w=r/16 remains unchanged.
