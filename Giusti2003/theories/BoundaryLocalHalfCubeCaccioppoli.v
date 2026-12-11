(** Giusti (2003), section 10.2, equation (10.20). Apply the
    weak cutoff estimate on a centred half-cube using a cutoff
    that may meet the flat face. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormDifferentialUP Hom CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms Bilinear MeasureUP MeasureRestriction MeasureIntegralUP
  PartialFunctionBasic MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic ExtendedRealOrderLimit
  VectorDaniellHypotheses TotalScalarCutoff RestrictedTotalLone MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction
  NormMetric NormClassOneUP NormClassOneDirectionalField NormRegularity NormHigherCurveDerivativeUP SmoothCompactSet
  InnerNormedTopology EuclideanDistributionMeasureContext.
From Giusti2003 Require Import BoundaryHalfCube BoundaryChartZeroTraceTest BoundaryRoundPatchMeasure.
From Giusti2003 Require Import BoundaryHalfCubeCutoff BoundarySquareRestriction.
From Giusti2003 Require Import BoundaryCaccioppoliCutoff BoundaryCaccioppoliWeak BoundaryScaledHalfCubeCutoff.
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
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation XT := (real_norm_metric_space GX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation half := [set x : E | 0 < x ord0].
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation mu := (measure_restrict Leb half).
Local Notation hm := (measure_restrict_is_measure hLeb half).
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

Theorem giusti_10_20_half_cube_caccioppoli_for_cutoff s r
    (eta : X -> R^o) (J : X -> Hom X R^o) (K : set E) (L : R) :
  norm_class_all_orders GX GS setT eta -> is_norm_class_one_field NX NS setT eta J ->
  compact K -> K `&` half `<=` Q r ->
  (forall x, Q s x -> eta x = 1 /\ J x = 0) -> (forall x, ~ K x -> eta x=0) ->
  (forall x, `|eta x| <= 1) -> 0 <= L -> (forall x y, `|J x y| <= L*NX y) ->
  forall (u : X -> Y) (F : X -> H) (theta : nat -> X -> Y) (a b : R) (a_j b_j : nat -> R),
    (forall phi, is_elliptic_system_test (Q r) phi -> I (fun x => elliptic_form_value A (F x) (D phi x)) 0) ->
    (forall j, is_elliptic_system_test half (theta j)) ->
    MY u a -> MH F b ->
    (forall j, MY (fun x => theta j x-u x) (a_j j)) ->
    (forall j, MH (fun x => D (theta j) x-F x) (b_j j)) ->
    Lim a_j -> Lim b_j ->
    exists d0 d,
      is_measure_integral (measure_restrict Leb (Q r)) (real_total_integrand (SqY u)) d0%:E /\
      is_measure_integral (measure_restrict Leb (Q s)) (real_total_integrand (SqH F)) d%:E /\
      c*d <= B*L^+2*d0.
Proof.
move=> hInf hEta hK hKP hEtaV hOff hEtaB hL hJ u F theta a b a_j b_j hWeak hTheta hU hF hV hG hLA hLB.
have hHalf x : half x -> norm_domain_interior NX half x := @giusti_8_5_flat_half_space_interior R n x.
have hSub t : Q t `<=` half.
  by move=> x hx; have /andP[hl _] := hx ord0; rewrite eqxx in hl.
have hR := @giusti_10_20_half_cube_measurable R n r.
have [_ [d0 [h0 _]]] := @giusti_10_3_square_moment_restrict R E Y (@euclidean_inner_product R k) hY
  Leb hLeb half (Q r) (hSub r) hR u a hU.1 hU.2.
have eMu : measure_restrict mu (Q r)=measure_restrict Leb (Q r).
  apply: funext=> S; rewrite /measure_restrict.
  congr (Leb _); apply/seteqP; split=> x.
  - by move=> [_ h].
  by move=> hx; split=> //; exact: (@hSub r x hx.1).
pose w := total_scalar_cutoff (Q r) (fun x => B*L^+2*(NY (u x))^+2).
have h0M : measure_measurable mu (Q r) := @measure_restrict_measurable R E Leb half (Q r) hR.
have hW : I w (B*L^+2*d0).
  apply: (@restricted_real_integral_cutoff_iff R E mu hm (Q r)
    (fun x => B*L^+2*(NY (u x))^+2) _ h0M).1.
  rewrite eMu.
  exact: (@real_total_integral_scale R E _ (measure_restrict_is_measure hLeb (Q r)) _ d0 (B*L^+2) h0).
have hKT := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
change (@compact XT ((fun x : X => x) @` K)) in hKT.
rewrite image_id in hKT.
pose C := @Build_smooth_compact_set R X NX GX setT K (fun _ _ => Logic.I) hKT.
pose J0 x := hom_comp (scalar_coefficient_linear_map (u x)) (J x).
have hMajor : measure_almost_everywhere mu [set x | elliptic_form_value A (J0 x) (J0 x) <= w x].
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb half))=> x hx.
  change (is_true (elliptic_form_value A (J0 x) (J0 x) <= w x)).
  case: (pselect (Q r x))=> hrx.
  - rewrite /w total_scalar_cutoff_on //.
    exact: (@giusti_10_20_cutoff_energy_pointwise R E m k A u J B L x (ltW hB) hL hAB (hJ x)).
  have hKx : ~ K x by move=> hk; exact: hrx (@hKP x (conj hk hx)).
  have eJ := @norm_differential_zero_off_compact R X R^o NX NS GX GS C eta J hOff
    (fun y => @norm_class_one_differential R X R^o NX NS setT eta J hEta y Logic.I) x hKx.
  have e0 : J0 x=0.
    rewrite /J0 eJ; apply: hom_ext=> y.
    rewrite hom_compE !hom_zeroE.
    change ((0:R)*:u x=0); exact: scale0r.
  by rewrite e0 /w total_scalar_cutoff_off // (bil0l (elliptic_form_symmetric_bilinear A).1) lexx.
have [d [hd hBound]] := @giusti_10_20_homogeneous_weak_caccioppoli_majorized R m k half A c B L
  hc hB hAB hRank hHalf (@giusti_10_3_half_space_measurable R n) hSep eta J hEta hInf hL hEtaB hJ
  (Q r) K (Q s) (@giusti_10_7_half_cube_interior R n r) hK hKP hOff (hSub s)
  (@giusti_10_20_half_cube_measurable R n s) hEtaV u F theta a b a_j b_j w _ hW hMajor
  hWeak hTheta hU hF hV hG hLA hLB.
exists d0,d; exact (conj h0 (conj hd hBound)).
Qed.

Theorem giusti_10_20_local_half_cube_caccioppoli s r : 0 < s -> s < r ->
  exists L : R, 0 <= L /\
  forall (u : X -> Y) (F : X -> H) (theta : nat -> X -> Y) (a b : R) (a_j b_j : nat -> R),
    (forall phi, is_elliptic_system_test (Q r) phi -> I (fun x => elliptic_form_value A (F x) (D phi x)) 0) ->
    (forall j, is_elliptic_system_test half (theta j)) ->
    MY u a -> MH F b ->
    (forall j, MY (fun x => theta j x-u x) (a_j j)) ->
    (forall j, MH (fun x => D (theta j) x-F x) (b_j j)) ->
    Lim a_j -> Lim b_j ->
    exists d0 d,
      is_measure_integral (measure_restrict Leb (Q r)) (real_total_integrand (SqY u)) d0%:E /\
      is_measure_integral (measure_restrict Leb (Q s)) (real_total_integrand (SqH F)) d%:E /\
      c*d <= B*L^+2*d0.
Proof.
move=> hs hr.
have [eta [J [K [L [hInf [hEta [hK [hKP [hEtaV [hOff [hEtaB [hL hJ]]]]]]]]]]]] :=
  @giusti_10_20_half_cube_cutoff R n s r hs hr.
exists L; split=> // u F theta a b a_j b_j hWeak hTheta hU hF hV hG hLA hLB.
exact: (@giusti_10_20_half_cube_caccioppoli_for_cutoff s r eta J K L hInf hEta hK hKP hEtaV hOff hEtaB hL hJ
  u F theta a b a_j b_j hWeak hTheta hU hF hV hG hLA hLB).
Qed.

Theorem giusti_10_20_scaled_half_cube_caccioppoli alpha : 0 < alpha -> alpha < 1 ->
  exists L : R, 0 <= L /\ forall r : R, 0 < r ->
  forall (u : X -> Y) (F : X -> H) (theta : nat -> X -> Y) (a b : R) (a_j b_j : nat -> R),
    (forall phi, is_elliptic_system_test (Q r) phi -> I (fun x => elliptic_form_value A (F x) (D phi x)) 0) ->
    (forall j, is_elliptic_system_test half (theta j)) ->
    MY u a -> MH F b ->
    (forall j, MY (fun x => theta j x-u x) (a_j j)) ->
    (forall j, MH (fun x => D (theta j) x-F x) (b_j j)) ->
    Lim a_j -> Lim b_j ->
    exists d0 d,
      is_measure_integral (measure_restrict Leb (Q r)) (real_total_integrand (SqY u)) d0%:E /\
      is_measure_integral (measure_restrict Leb (Q (r*alpha))) (real_total_integrand (SqH F)) d%:E /\
      c*d <= B*(L/r)^+2*d0.
Proof.
move=> hAlpha hAlpha1.
have [L [hL hCut]] := @giusti_10_20_scaled_half_cube_cutoff R n alpha hAlpha hAlpha1.
exists L; split=> // r hr.
have [eta [J [K [hInf [hEta [hK [hKP [hEtaV [hOff [hEtaB hJ]]]]]]]]]] := hCut r hr.
have hLr : 0 <= L/r := divr_ge0 hL (ltW hr).
exact: (@giusti_10_20_half_cube_caccioppoli_for_cutoff (r*alpha) r eta J K (L/r)
  hInf hEta hK hKP hEtaV hOff hEtaB hLr hJ).
Qed.
End BoundaryHalfCubeCaccioppoli.
