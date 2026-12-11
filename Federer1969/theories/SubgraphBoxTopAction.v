(** Federer (1969), 4.5.9, proof of (1), p. 486: steps F and G of the
    computation "S = ... = h_# p^*_# E^n = g_# E^n", localised.  For psi
    with spt psi in U(0, r): [h~_# boundary(E^(n+1) restricted A)](psi)
    = (-1)^n [g~_#(E^n restricted (-r, r)^n)](psi); the sides and the
    bottom of the box A are mapped by h~ outside U(0, r) (4.1.14,
    p. 371: spt f_# T is contained in f(spt T)), and h~ o p^* = g~.
    Supplied proof detail. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing Bilinear CurrentSpaces
  CurrentDensityAction EuclideanCharacteristicCurrent
  OpenEuclideanCharacteristicCurrent EuclideanLebesgueDimensions MeasureUP
  LipschitzUP LipschitzBasic CurrentFlatLipschitzPushforwardSealed
  CurrentBoundedCharacteristicFlat FiniteExteriorPowers NormalTopSlab
  CoveringFamilyUP MetricBoundedClosureLaws TopologicalBorel
  EuclideanDistributionMeasureContext ClosedCoordinateBoxConvex
  EuclideanBlockCoordinates EuclideanCoordinateMetric EuclideanCartesianMap
  EuclideanOneCoordinate CurrentCartesianDomain CurrentDomainTransport
  CurrentBoundary CurrentDegreeTransport CurrentDegreeTransportSupport
  CurrentLocallyFlatBoundary FlatCurrentsUP FlatCurrentUnion
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzComposition
  CurrentLipschitzPushforwardExtensional CurrentSupportAgreement
  CurrentTestExteriorDerivative SubgraphCurrentHead SubgraphCurrentRegionBorel
  SubgraphGraphMap SubgraphShearLipschitz SubgraphShearImage
  SubgraphLipschitzModification SubgraphBoxRegion SubgraphBoxAction
  SubgraphBoxBoundary SubgraphBoxProduct SubgraphBoxProductBoundary
  SubgraphBoxTop RealMetricBackground ScalarOrientedSegmentInterval
  CurrentCartesianProductSealed CurrentSupportGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [subgraph_domain_degree_transport]: identifying equal
    domains and identifying equal degrees commute (4.1.7, p. 356), as
    used in Federer 4.5.9, proof of (1), p. 486.  Supporting lemma. *)
Lemma subgraph_domain_degree_transport (R : realType)
    (h2 : (1 + 1 : R) != 0) N (U V : set (R_n R N))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R N)) U x)
    (hV : forall x, V x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R N)) V x)
    (e : U = V) a b (h : a = b) (T : @current_space R h2 N U hU a) :
  @current_degree_transport R h2 N V hV a b h
    (@current_domain_transport R h2 N U hU V e hV a T) =
  @current_domain_transport R h2 N U hU V e hV b
    (@current_degree_transport R h2 N U hU a b h T).
Proof.
subst V; have -> : hV = hU by exact: Prop_irrelevance.
by rewrite !current_domain_transport_refl.
Qed.

Section SubgraphBoxTopAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation EX := (inner_metric_space (@euclidean_inner_productP R (n + 1))).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation top :=
  (e_lambda (@coordinate_basis R (n + 1)) (ord_tuple (n + 1))).
Local Notation Leb := (@euclidean_lebesgue_measure R (n + 1)).
Local Notation C k := (@current_space R h2 (n + 1) Full hFull k).
Local Notation DT k := (@current_test_space R h2 (n + 1) Full hFull k).
Local Notation tv k := (@current_test_value R h2 (n + 1) Full hFull k).
Local Notation action k := (@current_value R h2 (n + 1) Full hFull k).
Local Notation Flat k := (@is_flat_current R h2 (n + 1) k Full hFull).
Local Notation CTr := (@current_degree_transport R h2 (n + 1) Full hFull).
Local Notation Tr := (@current_test_degree_transport R h2 (n + 1) Full hFull).
Local Notation bd k := (@current_boundary R h2 (n + 1) k Full hFull).
Local Notation dT k :=
  (@current_test_exterior_derivative R h2 (n + 1) k Full hFull).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R (real_norm_metric_space hNZ)
  (real_norm_metric_space hNA) setT f.
Variable r : R.
Hypothesis hr : 0 < r.
Variable c : R.
Hypothesis hc : forall x, NZ x < r -> `|f x| + r <= c.
Local Notation ft := (subgraph_lipschitz_modification f r).
Variable L : R.
Hypothesis hL : 0 <= L.
Hypothesis hf : forall y z, `|ft y - ft z| <= L * NZ (y - z).
Local Notation a := (subgraph_box_lower n r c).
Local Notation b := (subgraph_box_upper n r).
Local Notation A := (closed_coordinate_box a b).

Local Notation h := (subgraph_shear ft).
Local Notation hLoc := (@metric_lipschitz_is_local R
  (real_norm_metric_space hNX) (real_norm_metric_space hNX) setT h
  (subgraph_shear_metric_lipschitz hL hf)).
Local Notation hI := (fun (x : X) (_ : True) => Logic.I).
Local Notation Push k := (@CurrentFlatLipschitzPushforward.value R h2
  (n + 1) (n + 1) k Full Full hFull hFull h hI hLoc).
Local Notation hG := (subgraph_current_region_measurable f).1.
Local Notation E := (@euclidean_characteristic_current R h2 (n + 1) A
  (@subgraph_box_measurable R n r c)).
Local Notation hE := (@current_bounded_characteristic_flat R h2 (n + 1) A
  (@subgraph_box_measurable R n r c) (subgraph_box_bounded hr hc)).
Local Notation hFullZ :=
  (fun (x : Z) (_ : True) => norm_full_domain_interior NZ x).
Local Notation NW := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hFullW :=
  (fun (x : R_n R 1) (_ : True) => norm_full_domain_interior NW x).
Local Notation AB := (@euclidean_cartesian_set R n 1 setT setT).
Local Notation hAB := (@current_cartesian_domain_open R n 1 (fun _ => True)
  (fun _ => True) hFullZ hFullW).
Local Notation tp := (@current_domain_transport R h2 (n + 1) AB hAB
  (fun _ => True) (@subgraph_box_product_domain R n) hFull).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).
Local Notation gt := (subgraph_graph_map ft).
Local Notation iota := (@subgraph_graph_map R n (fun _ => 0)).

(** Source for [subgraph_box_height_positive]: c > 0, Federer 4.5.9,
    proof of (1), p. 486 (|f(0)| + r <= c).  Supporting lemma. *)
Lemma subgraph_box_height_positive : 0 < c.
Proof.
have := hc (x := 0); rewrite inner_norm0 => /(_ hr) h0.
by apply: lt_le_trans h0; rewrite ltr_wpDl.
Qed.

(** Source for [subgraph_box_bad_shear]: h~ maps the sides and the
    bottom of the box outside U(0, r), Federer 4.5.9, proof of (1),
    p. 486 (|f(x)| + r <= c for |x| < r).  Supporting lemma (supplied
    proof detail). *)
Lemma subgraph_box_bad_shear (y : X) :
  @subgraph_box_bad R n r c y -> r <= NX (h y).
Proof.
have hp : r <= NZ (p y) -> r <= NX (h y).
  move=> hry; apply: le_trans hry _.
  by rewrite -(subgraph_shear_projection ft y) subgraph_projection_norm.
have hs : euclidean_block_split y = (p y, [ffun => Y y]).
  by rewrite -{1}(subgraph_join_split y) euclidean_block_joinK.
have hs1 := congr1 fst hs; have hs2 := congr1 snd hs.
rewrite /euclidean_block_split /= in hs1 hs2.
rewrite /subgraph_box_bad /= hs1 hs2 => -[//|hY].
have {}hY : Y y = - c.
  move: (congr1 (fun v : R_n R 1 => v ord0) hY).
  rewrite /euclidean_one_embed !ffunE => <-.
  exact: normal_top_height_value.
case: (leP r (NZ (p y))) => [/hp //|hyr].
have hfy := hc hyr.
apply: le_trans (euclidean_coordinate_norm_bound (rshift n ord0) (h y)).
rewrite -normal_top_height_value subgraph_shear_height hY.
rewrite (subgraph_lipschitz_modification_agree f (ltW hyr)).
have hc0 := subgraph_box_height_positive.
rewrite addrC -opprB normrN; apply: le_trans (lerB_dist _ _).
by rewrite (ger0_norm (ltW hc0)) lerBrDr addrC.
Qed.

(** Source for [subgraph_box_top_shear]: h~ o p^* = g~, Federer 4.5.9,
    proof of (1), p. 486 ("g = h o p^*").  Supporting lemma. *)
Lemma subgraph_box_top_shear (x : Z) : h (iota x) = gt x.
Proof.
rewrite /subgraph_shear /subgraph_graph_map subgraph_join_projection.
by rewrite subgraph_join_height ffunE add0r.
Qed.

Local Notation Qo := (@subgraph_open_cube R n r).
Local Notation hQo := (@subgraph_open_cube_measurable R n r hr).
Local Notation S := (@open_euclidean_characteristic_current R h2 n setT
  hFullZ Qo hQo).
Local Notation hS := (@subgraph_open_cube_flat R h2 n r hr).
Local Notation Io := (@euclidean_one_project R @^-1`
  (`]- c, 0[ : set (real_line_metric R))).
Local Notation hIo := (@scalar_segment_interval_measurable R (- c) 0).
Local Notation I := (@open_euclidean_characteristic_current R h2 1 setT
  hFullW Io hIo).
Local Notation Prod := (@CartesianCurrentProduct.value R h2 n 1 n 1
  setT setT hFullZ hFullW S I).
Local Notation CTrAB := (@current_degree_transport R h2 (n + 1) AB hAB).
Local Notation bdAB k := (@current_boundary R h2 (n + 1) k AB hAB).
Local Notation hLocI := (@subgraph_zero_lipschitz R n).
Local Notation PushI := (@CurrentFlatLipschitzPushforward.value R h2 n
  (n + 1) n (fun _ => True) Full hFullZ hFull iota (fun _ _ => Logic.I)
  hLocI).
Local Notation hPI := (proj1 (@CurrentFlatLipschitzPushforward.laws R h2 n
  (n + 1) n (fun _ => True) Full hFullZ hFull iota (fun _ _ => Logic.I)
  hLocI S hS)).
Local Notation hLocG := (@metric_lipschitz_is_local R
  (real_norm_metric_space hNZ) (real_norm_metric_space hNX) setT gt
  (subgraph_graph_metric_lipschitz hL hf)).
Local Notation PushG := (@CurrentFlatLipschitzPushforward.value R h2 n
  (n + 1) n (fun _ => True) Full hFullZ hFull gt (fun _ _ => Logic.I) hLocG).

(** Source for [subgraph_box_boundary_top]: [h~_# boundary(E^(n+1)
    restricted A)](psi) = (-1)^n [g~_#(E^n restricted (-r, r)^n)](psi)
    whenever spt psi is contained in U(0, r), Federer 4.5.9, proof of
    (1), p. 486 ("= h_# p^*_# E^n = g_# E^n", 4.1.8, p. 360, and
    4.1.14, p. 371), localised.  Supporting lemma (supplied proof
    detail). *)
Lemma subgraph_box_boundary_top (psi : DT n) :
  (forall y, @current_test_support R h2 (n + 1) n Full hFull psi y ->
    NX y < r) ->
  action n (subgraph_box_boundary_pushforward h2 hr hc hL hf) psi =
  (-1) ^+ n * action n (PushG S hS) psi.
Proof.
move=> hpsi; have hc0 := subgraph_box_height_positive.
pose D0 := bdAB n (CTrAB (addn1 n) Prod) -
  (-1) ^+ n *: @subgraph_box_top R h2 n r hr.
have eB : bd n (CTr (addn1 n) E) = (-1) ^+ n *: PushI S hS + tp n D0.
  rewrite -(@subgraph_box_product R h2 n r c hr hc0).
  rewrite subgraph_domain_degree_transport -current_domain_transport_boundary.
  rewrite -subgraph_box_top_pushforward /D0.
  by rewrite -hom_linear addrC subrK.
have hD : Flat n (tp n D0).
  have -> : tp n D0 =
      (- (-1) ^+ n) *: PushI S hS + bd n (CTr (addn1 n) E).
    by rewrite eB scaleNr addKr.
  exact: flat_current_linear_combination hPI
    (flat_current_boundary (subgraph_box_transport_flat h2 hr hc)).
rewrite /subgraph_box_boundary_pushforward.
rewrite (@current_flat_lipschitz_pushforward_congruence R h2 (n + 1) (n + 1)
  n Full Full hFull hFull h hI hLoc _ _ _
  (flat_current_linear_combination _ hPI hD) eB).
rewrite current_flat_lipschitz_pushforward_linear.
rewrite (hom_linear (@current_value R h2 (n + 1) Full hFull n)).
rewrite hom_addE hom_scaleE.
have -> : action n (Push n (tp n D0) hD) psi = 0.
  apply: current_test_disjoint_support_zero => y.
  move=> /current_flat_lipschitz_pushforward_support [z hz <-] /hpsi.
  rewrite current_domain_transport_support in hz.
  have := subgraph_box_bad_shear
    (@subgraph_box_boundary_split R h2 n r c hr hc0 _ hz).
  by rewrite leNgt => /negP.
rewrite addr0 -(@current_flat_lipschitz_pushforward_composition R h2 n
  (n + 1) (n + 1) n (fun _ => True) Full Full hFullZ hFull hFull iota h
  (fun _ _ => Logic.I) hI hLocI hLoc S hS).
by rewrite (@current_flat_lipschitz_pushforward_domain_agreement R h2 n
  (n + 1) n (fun _ => True) Full hFullZ hFull _ gt _ (fun _ _ => Logic.I) _
  hLocG
  (fun x _ => subgraph_box_top_shear x)).
Qed.

End SubgraphBoxTopAction.
