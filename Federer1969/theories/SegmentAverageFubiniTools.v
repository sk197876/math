(** Federer (1969), 5.2.15, pp. 555–556: supporting facts for the
    interchange of the integral over R^m with the average over
    0 <= t <= 1 in the definition of P_nu. Uniform Riemann–Stieltjes
    sums of 2.5.17, p. 111, are bounded by the supremum of the
    integrand; a product of a function continuous on an open set and
    a continuous function vanishing near the complement is continuous;
    the complement of a compact set is a neighbourhood of each of its
    points; Lebesgue integrals are invariant under translations,
    2.7.16, p. 135. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import RealMetricBackground RealNormUP NormMetric
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  NormDifferentialUP NormClassOneUP NormClassZeroArithmetic
  NormClassZeroScalarProduct NormBoundedLinearTopology
  CurveArcLength StieltjesSums StieltjesIntegral StieltjesMonotone
  StieltjesLebesgueInduced
  PartialFunctionUP PartialZeroExtension PartialFunctionPrecomposition
  MeasureUP MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralGraphEquivalence SummableRealFunctionUP
  EuclideanLebesgueDimensions EuclideanAffineSubsetIntegral
  SegmentAverage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [segment_uniform_sums_bound]: the uniform sums with
    left tags of 2.5.17, p. 111, for the identity on [0, 1] are
    bounded by a bound of the integrand on [0, 1]; used for the
    sums approximating the averages in Federer 5.2.15, p. 555. *)
Lemma segment_uniform_sums_bound (R : realType) (f : R -> R) (M : R)
    (n : nat) :
  (forall t, 0 <= t <= 1 -> `|f t| <= M) ->
  `|uniform_sums (fun t : R => t) f 0 1 n| <= M.
Proof.
move=> hM.
have hM0 : 0 <= M.
  by apply: le_trans (normr_ge0 (f 0)) _; apply: hM; rewrite lexx ler01.
have hw := @uniform_partition_is R 0 1 n ler01.
have h2 := stieltjes_sum_bound (fun t : R => t) hw hM.
have hne : tagged_points (uniform_partition (0 : R) 1 n) <> [::].
  by move=> h; have := tagged_partition_a_mem hw; rewrite h.
have h3 := absolute_chain_le_variation
  (@identity_locally_finite_variation R) ler01
  (tagged_points_sorted hw.1) (tagged_points_head0 hw)
  (tagged_points_last0 hw) hne.
have hv := @monotone_total_variation R (fun t : R => t)
  (@identity_nondecreasing R) 0 1 ler01.
rewrite hv subr0 in h3.
rewrite /uniform_sums; apply: le_trans h2 _.
by rewrite -[X in _ <= X]mulr1; exact: ler_wpM2l.
Qed.

Section SegmentFubiniTools.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation NS := (fun s : R^o => `|s|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation mu := (@euclidean_lebesgue_measure R m).

(** Source for [segment_compact_exterior]: a compact set is closed,
    so its complement is a neighbourhood of each of its points;
    supporting the supports of the integrands of P_nu in Federer
    5.2.15, p. 555. *)
Lemma segment_compact_exterior (K : set X) (b : X) :
  @compact NT K -> ~ K b -> norm_domain_interior NX (~` K) b.
Proof.
move=> hK hb.
have hC : @closed NT K := compact_closed (@metric_hausdorff R NT) hK.
have hO : @open NT (~` K) := closed_openC hC.
apply/(@norm_domain_interior_neighbourhood R X NX GX (~` K) b).
by rewrite openE in hO; exact: hO.
Qed.

(** Source for [segment_class_zero_translate]: translation of a
    continuous function, supporting phi(x - t h) and beta(x + t h) in
    Federer 5.2.15, p. 555. *)
Lemma segment_class_zero_translate (A : X -> Prop) (f : X -> R) (z : X) :
  norm_class_zero NX NS A f ->
  norm_class_zero NX NS (fun x => A (x + z)) (fun x => f (x + z)).
Proof.
move=> hf a ha; have [[r [hr hrA]] hc] := hf _ ha; split.
  by exists r; split=> // u hu; rewrite addrAC; exact: hrA.
move=> e he; have [d [hd hD]] := hc e he; exists d; split=> // u hu hud.
by rewrite addrAC; apply: hD=> //; rewrite -addrAC.
Qed.

(** Source for [segment_cutoff_product_class]: a function continuous
    on A times a continuous function vanishing near each point
    outside A is continuous on the whole space; supporting the
    integrands beta(x) phi(x - t h) of P_nu in Federer 5.2.15, p. 555. *)
Lemma segment_cutoff_product_class (A : X -> Prop) (f g : X -> R) :
  norm_class_zero NX NS (fun _ => True) f ->
  norm_class_zero NX NS A g ->
  (forall a, ~ A a -> norm_domain_interior NX [set x | f x = 0] a) ->
  norm_class_zero NX NS (fun _ => True) (fun x => g x * f x).
Proof.
move=> hf hg hout a _; split.
  by exists 1; split=> //; exact: ltr01.
move=> e he; have [ha|ha] := pselect (A a).
- have hfA : norm_class_zero NX NS A f.
    move=> b hb; split; first exact: (hg b hb).1.
    move=> e' he'; have [d [hd hD]] := (hf b Logic.I).2 e' he'.
    by exists d; split=> // u _ hu; exact: hD.
  have hp := norm_class_zero_scalar_product GS hg hfA.
  have [r [hr hrA]] := (hg a ha).1.
  have [d [hd hD]] := (hp a ha).2 e he.
  exists (Num.min d r); split; first by rewrite lt_min hd hr.
  move=> u _ hu; move: hu; rewrite lt_min=> /andP [hud hur].
  exact: (hD u (hrA u hur) hud).
- have [r [hr hr0]] := hout a ha.
  exists r; split=> // u _ hu.
  have h0 : f (a + u) = 0 := hr0 u hu.
  have h1 : f a = 0.
    by have := hr0 0; rewrite addr0; apply; rewrite (real_seminorm_zero GX.1).
  by rewrite h0 h1 !mulr0 subrr normr0.
Qed.

(** Source for [segment_translation_integral]: Lebesgue integrals
    over R^m are invariant under translations, Federer 2.7.16,
    p. 135; used for the integrals of P_nu in Federer 5.2.15, p. 555. *)
Lemma segment_translation_integral (F : X -> R) (z : X) (a : \bar R) :
  is_measure_integral mu (real_total_integrand F) a ->
  is_measure_integral mu (real_total_integrand (fun y => F (z + y))) a.
Proof.
move=> hF.
have hT : (fun x : X => z + x) @` setT = setT.
  apply/seteqP; split=> // y _; exists (- z + y)=> //.
  by rewrite addrA subrr add0r.
have h1 : is_measure_subset_integral mu setT (real_total_integrand F) a.
  apply: (measure_integral_graph_equivalent _ hF)=> x y.
  by rewrite (partial_function_zero_extension_on _ _ _ (Logic.I : setT x)).
rewrite -hT in h1.
have h2 := (euclidean_translation_subset_integral_iff z setT _ a).1 h1.
apply: (measure_integral_graph_equivalent _ h2)=> x y.
rewrite (partial_function_zero_extension_on _ _ _ (Logic.I : setT x)).
change (partial_function_graph (real_total_integrand F) (z + x) y <->
  partial_function_graph (real_total_integrand (fun y => F (z + y))) x y).
by rewrite !real_total_integrand_graph.
Qed.

End SegmentFubiniTools.
