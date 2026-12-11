(** Giusti (2003), section 10.2, equation (10.20). Apply the
    weak cutoff estimate on a centred half-cube using a cutoff
    that may meet the flat face. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormDifferentialUP Hom CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms MeasureUP MeasureRestriction MeasureIntegralUP
  PartialFunctionBasic MeasurableFunctionUP SummableRealFunctionUP ExtendedRealOrderLimit VectorDaniellHypotheses.
From Giusti2003 Require Import BoundaryHalfCube BoundaryChartZeroTraceTest BoundaryRoundPatchMeasure.
From Giusti2003 Require Import BoundaryCaccioppoliWeak BoundaryHalfCubeCutoff.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHalfCubeCaccioppoli.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation half := [set x : E | 0 < x ord0].
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation mu := (measure_restrict Leb half).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation MY f a := (M YT f /\ I (SqY f) a).
Local Notation MH f a := (M HT f /\ I (SqH f) a).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Local Notation rank_one := (@euclidean_rank_one_hom R m k).
Variables (A : S_m H R^o 2) (c B : R).
Hypotheses (hc : 0 < c) (hB : 0 < B) (hAB : (op A <= B%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank_one v w) (rank_one v w)).
Hypothesis hSep : is_separable_normed_space GH.

Theorem giusti_10_20_half_cube_caccioppoli s r : 0 < s -> s < r ->
  exists L : R, 0 <= L /\
  forall (u : X -> Y) (F : X -> H) (theta : nat -> X -> Y) (a b : R) (a_j b_j : nat -> R),
    (forall phi, is_elliptic_system_test (Q r) phi -> I (fun x => elliptic_form_value A (F x) (D phi x)) 0) ->
    (forall j, is_elliptic_system_test half (theta j)) ->
    MY u a -> MH F b ->
    (forall j, MY (fun x => theta j x-u x) (a_j j)) ->
    (forall j, MH (fun x => D (theta j) x-F x) (b_j j)) ->
    Lim a_j -> Lim b_j ->
    exists d, is_measure_integral (measure_restrict Leb (Q s)) (real_total_integrand (SqH F)) d%:E /\
      c*d <= B*L^+2*a.
Proof.
move=> hs hr.
have [eta [J [K [L [hInf [hEta [hK [hKP [hEtaV [hOff [hEtaB [hL hJ]]]]]]]]]]]] :=
  @giusti_10_20_half_cube_cutoff R n s r hs hr.
exists L; split=> // u F theta a b a_j b_j hWeak hTheta hU hF hV hG hLA hLB.
have hHalf x : half x -> norm_domain_interior NX half x := @giusti_8_5_flat_half_space_interior R n x.
have hSub : Q s `<=` half.
  by move=> x hx; have /andP[hl _] := hx ord0; rewrite eqxx in hl.
exact: (@giusti_10_20_homogeneous_weak_caccioppoli R m k half A c B L
  hc hB hAB hRank hHalf (@giusti_10_3_half_space_measurable R n) hSep eta J hEta hInf hL hEtaB hJ
  (Q r) K (Q s) (@giusti_10_7_half_cube_interior R n r) hK hKP hOff hSub
  (@giusti_10_20_half_cube_measurable R n s) hEtaV u F theta a b a_j b_j
  hWeak hTheta hU hF hV hG hLA hLB).
Qed.
End BoundaryHalfCubeCaccioppoli.
