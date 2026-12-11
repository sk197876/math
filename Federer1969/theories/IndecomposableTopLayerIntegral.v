(** Federer (1969), 4.2.25(g), p. 423. A compactly carried
    first positive layer is rectifiable. Finite boundary mass makes
    it integral by the boundary criterion of 4.2.16(2), p. 413. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness
  NormDifferentialUP NormOpenDomainLaws
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentMassSealed
  RectifiableCurrentApproximationUP IntegralCurrentClassesUP
  EuclideanLebesgueDimensions MeasureUP MeasurableFunctionUP
  SummableRealFunctionUP
  BoundedCharacteristicRectifiable BoundaryRectifiabilityLocalReplacement
  IntegralClosureStatements IntegralClosureUnconditional IntegralClosureBall
  NormalTopCoefficient SubgraphHeightSliceGeometry
  SubgraphHeightLevelPushforward
  IndecomposableTopLayer.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section IndecomposableTopLayerRectifiable.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation Index := (smooth_compact_set hNZ setT).
Local Notation rect K :=
  (@is_rectifiable_current_supported_in R h2 n n setT hV K).
Variable f : Z -> R.
Hypothesis hf : is_measure_measurable_function Leb (real_total_integrand f).
Local Notation Q := (@indecomposable_top_layer R h2 n f hf).
Local Notation B := (@subgraph_height_superlevel R n f 1).
Local Notation hB := (@subgraph_height_superlevel_measurable R n f 1 hf).

(** Source for [indecomposable_top_layer_rectifiable_ball]: the
    first layer in Federer 4.2.25(g), p. 423, is rectifiable by the
    bounded characteristic construction of 4.1.28, p. 386. The
    closed ball also serves as a retract for 4.2.16(2), p. 413. *)
Lemma indecomposable_top_layer_rectifiable_ball (K : Index) :
  (forall x, ~ smooth_compact_carrier K x -> f x = 0) ->
  exists r : R, 0 <= r /\ rect (@closed_ball_index R n 0 r) Q.
Proof.
move=> hOff.
have hBK : B `<=` smooth_compact_carrier K.
  move=> x hx; apply: contrapT => hn.
  change (is_true (1 <= f x)) in hx.
  by move: hx; rewrite (hOff x hn) ler10.
have [r [hr [hK _]]] := @integral_closure_common_ball R n K K.
pose L := @closed_ball_index R n 0 (r + 1).
have hKL x : smooth_compact_carrier K x ->
    norm_domain_interior NZ (smooth_compact_carrier L) x.
  move=> hx.
  have hNear : NZ (x - 0) <= r := hK x hx.
  have hOpen : NZ (x - 0) < r + 1.
    apply: le_lt_trans hNear _.
    by rewrite ltrDl.
  have [rho [hpos hBall]] := @norm_open_ball_domain_interior R Z NZ hNZ
    0 (r + 1) x hOpen.
  exists rho; split=> // z hz.
  exact: ltW (hBall z hz).
exists (r + 1); split; first exact: addr_ge0 hr ler01.
exact: (@bounded_characteristic_rectifiable_neighbourhood R h2 n setT hV
  K L hKL B hB hBK).
Qed.

(** Source for [indecomposable_top_layer_rectifiable]: the original
    first superlevel characteristic current is compactly supported
    rectifiable in the application of Federer 4.2.25(g), p. 423. *)
Lemma indecomposable_top_layer_rectifiable (K : Index) :
  (forall x, ~ smooth_compact_carrier K x -> f x = 0) ->
  @is_rectifiable_current R h2 n setT hV n Q.
Proof.
move=> hOff.
have [r [_ hRect]] := @indecomposable_top_layer_rectifiable_ball K hOff.
by exists (@closed_ball_index R n 0 r).
Qed.
End IndecomposableTopLayerRectifiable.

Section IndecomposableTopLayerIntegral.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hFull := (fun (x : Z) (_ : True) =>
  @norm_full_domain_interior R Z NZ x).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation Index := (smooth_compact_set hNZ setT).
Local Notation Mb := (@CurrentMass.value R h2 n d setT hV).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Variable f : Z -> R.
Hypothesis hf : is_measure_measurable_function Leb (real_total_integrand f).
Local Notation Q := (@indecomposable_top_layer R h2 n f hf).

(** Source for [indecomposable_top_layer_integral]: the first layer
    in the application of 4.5.9(13), p. 483, to Federer 4.2.25(g),
    p. 423, is an integral current by its compact rectifiability
    and finite boundary mass, using 4.2.16(2), p. 413. *)
Lemma indecomposable_top_layer_integral (K : Index) :
  (forall x, ~ smooth_compact_carrier K x -> f x = 0) ->
  (Mb (bd Q) < +oo)%E ->
  @is_integral_current R h2 n setT hV n Q.
Proof.
move=> hOff hFinite.
have [r [hr hRect]] := @indecomposable_top_layer_rectifiable_ball
  R h2 n f hf K hOff.
pose L := @closed_ball_index R n 0 r.
have hLaw (hI : forall x : Z, setT x -> norm_domain_interior NZ setT x)
    (S : @current_space R h2 n setT hI n) :
  @is_rectifiable_current_supported_in R h2 n n setT hI L S ->
  (@CurrentMass.value R h2 n d setT hI
    (@current_boundary R h2 n d setT hI S) < +oo)%E ->
  @is_integral_current_supported_in R h2 n setT hI n L S.
  have eI : hI = hFull := Prop_irrelevance _ _.
  move: S; rewrite eI=> S hS hBd.
  have hRetract := @integral_closure_ball_retract R n 0 r hr.
  apply: ((@federer_4_2_16_2_unconditional R h2 n d L hRetract S).1).
  by split.
exists L.
exact: (@hLaw hV Q hRect hFinite).
Qed.
End IndecomposableTopLayerIntegral.
