(** Giusti (2003), Proposition 10.1 and Theorem 10.3, (10.11).
    Choose a single range of tangential steps from the compact
    cutoff support. Apply the tested estimate throughout that range. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  Hom NormHigherCurveDerivativeUP DifferenceQuotientBasics NormDifferentialUP NormClassOneUP
  NormRegularity CurrentMapDifferential EuclideanRankOneInner EuclideanCoordinateMetric
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP VectorDaniellPairingMeasurability VectorDaniellHypotheses
  ExtendedRealOrderLimit EllipticSystemForms EllipticTestExtension EllipticL2 EllipticL2SquaredIntegral
  SymmetricForms SymmetricOperatorNorm RealMetricBackground BorelFunctionUP EuclideanAdditiveGroup.
From Giusti2003 Require Import BoundaryPrincipalEnergy BoundaryChartZeroTraceTest.
From Giusti2003 Require Import BoundaryVolumePatchFromApproximation BoundarySupportShift.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryUniformVolumePatch.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation dotH := (@euclidean_hom_inner_product R n.+1 k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation YN := (real_norm_metric_space GY).
Local Notation HT := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation mu := (measure_restrict Leb half).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R n.+1) half).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation Mf T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation MY f a := (Mf YT f /\ I (SqY f) a).
Local Notation MH f a := (Mf HT f /\ I (SqH f) a).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation D f := (@current_map_differential R n.+1 k setT f).
Hypotheses (hHalf : measure_measurable Leb half) (hSepY : is_separable_normed_space GY)
  (hSepH : is_separable_normed_space GH).
Variables (eta : X -> R^o) (J : X -> Hom X R^o) (L : R).
Hypotheses (hEta : is_norm_class_one_field NX NS setT eta J)
  (hInf : norm_class_all_orders GX GS half eta)
  (hL : 0 <= L) (hEtaB : forall x, `|eta x| <= 1)
  (hJ : forall x y, `|J x y| <= L*NX y).
Variables (domain K : set E).
Hypotheses (hDomain : forall x, domain x -> norm_domain_interior NX domain x)
  (hK : compact K) (hKD : K `<=` domain)
  (hOff : forall x, ~ K x -> eta x = 0 /\ J x = 0).
Local Notation P := (half `&` domain).
Local Notation e := (@coordinate_basis R n.+1).
Local Notation Q b t f := (difference_quotient_dir f b t).
Local Notation Z b t f := (fun x => hom_comp (@scalar_coefficient_linear_map R Y (Q b t f x)) (J x)).
Local Notation G b t f F := (@giusti_10_1_squared_cutoff_gradient R E H eta (Q b t F) (Z b t f)).
Local Notation W b t f F := (@giusti_10_1_cutoff_gradient R E H eta (Q b t F) (Z b t f)).
Variables (A : X -> S_m H R^o 2) (u g : X -> Y) (Du : X -> H).
Variables (M l : R).
Variable frozen : S_m H R^o 2.
Variable c : R.
Local Notation rank_one := (@euclidean_rank_one_hom R n.+1 k).
Local Notation cut a t := (fun x => eta x*:Q a t Du x).
Local Notation alpha := (c/2).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Hypotheses (hAB : forall p q, is_borel_function (fun x : E => (elliptic_form_value (A x) p q : RT)))
  (hM : 0 < M) (hA : forall x, (op (A x) <= M%:E)%E).
Hypotheses (hc : 0 < c) (hFrozen : (op frozen <= M%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value frozen (rank_one v w) (rank_one v w))
  (hLip : forall x y, domain x -> domain y -> (op (A y-A x)%R <= (l*NX (y-x))%:E)%E)
  (hOsc : forall x, domain x -> (op (frozen-A x)%R <= alpha%:E)%E).
Local Notation load f := (fun x => dotY (g x) (f x)).
Local Notation pair F := (fun x => elliptic_form_value (A x) (Du x) (F x)).
Hypothesis hWeak : forall theta, is_elliptic_system_test P theta ->
  exists s, I (load theta) s /\ I (pair (D theta)) s.

Theorem giusti_10_3_uniform_volume_patch (u_j : nat -> X -> Y)
    a b g0 (a_j b_j : nat -> R) :
  0 <= l ->
  (forall j, is_elliptic_system_test half (u_j j)) ->
  MY u a -> MH Du b -> MY g g0 ->
  (forall j, MY (fun x => u_j j x-u x) (a_j j)) ->
  (forall j, MH (fun x => D (u_j j) x-Du x) (b_j j)) ->
  Lim a_j -> Lim b_j ->
  let C1 := 2*((2*M+1)/alpha+1) in
  let C2 := 2*((alpha+1)/alpha^+2) in
  exists step, 0 < step /\ forall (s : 'I_n) t, 0 < t -> t < step ->
    let z := cut (e (lift ord0 s)) t in
    Mf HT z /\ exists h, I (SqH z) h /\
      h <= (C1*L^+2+3*C2*(l^+2))*b+3*C2*g0.
Proof.
move=> hl huj hu hDu hg hUE hDE hLA hLB C1 C2.
have [step [hs hStep]] := @giusti_10_3_patch_support_small_translates R n.+1 K domain hK hKD hDomain.
have hPO x (hx : P x) : norm_domain_interior NX P x.
  have [d1 [h1 hHalfStep]] := @giusti_8_5_flat_half_space_interior R n x hx.1.
  have [d2 [h2 hDimStep]] := @hDomain x hx.2.
  exists (Order.min d1 d2); split; first by rewrite lt_min h1 h2.
  move=> y; rewrite lt_min=> /andP[hy1 hy2].
  exact: (conj (hHalfStep y hy1) (hDimStep y hy2)).
have hKC := compact_closed (@metric_hausdorff R E) hK.
have hPsub : forall x, P x -> half x := fun _ h => h.1.
exists step; split=> // s t ht htS z.
pose a0 := e (lift ord0 s).
have hN : NX a0 <= 1 by rewrite /a0 euclidean_coordinate_unit_norm.
have hHead : normal a0 = 0 by rewrite /a0 /coordinate_head /coordinate_basis ffunE eq_sym lift_eqF.
have [hFor hBack] := @hStep a0 t hN ltac:(by rewrite ger0_norm ?ltW).
have hZ x (hx : ~ K x) : Z a0 t u x = 0.
  apply: hom_ext=> y.
  rewrite (@hOff x hx).2 hom_compE !hom_zeroE /scalar_coefficient_linear_map /=.
  by rewrite scale0r.
have hW x (hx : ~ K x) : W a0 t u Du x = 0.
  by rewrite /giusti_10_1_cutoff_gradient hZ // (@hOff x hx).1 scale0r add0r.
have hV x (hx : ~ K x) : G a0 t u Du x = 0.
  by rewrite /giusti_10_1_squared_cutoff_gradient hZ // (@hOff x hx).1 expr0n // !scale0r scaler0 add0r.
have hZSupp x (hx : Z a0 t u x <> 0) : domain (x+t*:a0).
  have hKx : K x.
    case: (pselect (K x))=> // hOutside.
    by case: hx; exact: (@hZ x hOutside).
  exact: (@hFor x hKx).2.
have hVSupp x (hx : G a0 t u Du x <> 0) : domain x /\ domain (x+t*:a0).
  apply: hFor.
  case: (pselect (K x))=> // hOutside.
  by case: hx; exact: (@hV x hOutside).
have hOsc' x (hx : W a0 t u Du x <> 0) : (op (frozen-A (x+t*:a0))%R <= alpha%:E)%E.
  apply: hOsc.
  have hKx : K x.
    case: (pselect (K x))=> // hOutside.
    by case: hx; exact: (@hW x hOutside).
  exact: (@hFor x hKx).2.
have hInside x (hx : half x) (hy : K x \/ K (x+(-t)*:a0)) : P x :=
  conj hx (@hBack x hy).
exact: (@giusti_10_3_volume_patch_from_approximation R n k a0 t hHead hN (lt0r_neq0 ht)
  hHalf hSepY hSepH eta J L hEta hInf hL hEtaB hJ P K hPO hPsub hKC
  (fun x hx => (@hOff x hx).1) hInside A u g Du M l domain frozen c
  hAB hM hA hc hFrozen hRank hLip hVSupp hZSupp hOsc' hWeak
  u_j a b g0 a_j b_j hl huj hu hDu hg hUE hDE hLA hLB).
Qed.
End BoundaryUniformVolumePatch.
