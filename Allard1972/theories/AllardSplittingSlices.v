(** Allard (1972), proof of 6.1, p. 457. The application of 4.10(2) in the
    proof of 6.1: for the function f(x) = |T^⊥(x − ỹ)| and 0 < a < b, the
    varifolds V ⌞ {(x, S) : f(x) > τ} and V ⌞ {(x, S) : f(x) < τ} have Radon
    first variation for L^1 almost all τ with a < τ < b, and for every
    compact subset B of W
      ∫^*_a^b ||δ(V ⌞ {f > τ})|| B dL^1 τ ≤ ∫_{B × G(n,k)} ||S − T|| dV + (b − a) ||δV|| B,
    and likewise for V ⌞ {f < τ}. The second case applies 4.10(2) to −f on
    {r : −b < r < −a} and uses the invariance of L^1 under τ ↦ −τ. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom RealMetricBackground RealNormUP HilbertFormCompactness NormDifferentialUP NormRegularity
  DifferentialGradientUP TopologicalBorel MeasureUP MeasureBasic MeasureAlmostUP
  MeasureSupport MeasureSubsetIntegral SummableRealFunctionUP PartialFunctionUP
  PartialFunctionBasic ExtendedRealOrderTopology LebesgueScalarMeasure HomSpaceTopology
  EuclideanHomOperator MetricClosedBalls MetricSubsetBackground MeasurePushforward
  NormMetricScaleContinuity.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardOrthogonalComplement AllardSliceVariationStatement
  AllardSliceSelection AllardSplittingFunction AllardSplittingLocal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardSplittingSlices.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation G := (projection_grassmann R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation UI A g := (measure_subset_upper_integral lambda A
  (partial_function_total (g : S -> extended_real_line R))).

Variable W : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` W)).
Local Notation variation V := (@allard_local_total_first_variation R n k W V).
Local Notation slice V f r := (variation (allard_superlevel_varifold V f r)).
Local Notation radon V := (forall C : set X, compact C -> C `<=` W -> (variation V C < +oo)%E).

(** Source for [allard_slice_integral_bound]: Allard 4.10(2), p. 441,
    combined with the bound |S(grad φ(x))| ≤ ||S − T|| where a < φ(x) < b
    and ||δV|| (B ∩ {φ > r}) ≤ ||δV|| B. Supporting lemma. *)
Lemma allard_slice_integral_bound (h4102 : allard_4_10_2_statement R n k)
    (V : set L -> \bar R) (T : G) (phi : X -> R^o) (Dphi : X -> Hom E R^o) (gradphi : X -> E)
    (O : set X) (a b : R) (B : set X) :
  open W -> @allard_local_varifold R n k W V -> radon V -> a < b ->
  continuous (phi : X -> S) -> open O -> O `<=` W ->
  W `&` [set x | a <= phi x <= b] `<=` O ->
  norm_class_all_orders (inner_norm_real_norm P) (@scalar_absolute_value_norm R) O phi ->
  (forall x, O x -> has_norm_differential N (fun t : R^o => `|t|) O phi x (Dphi x)) ->
  (forall x, O x -> is_differential_gradient (@euclidean_inner_product R n) (Dphi x) (gradphi x)) ->
  (forall (x : X) (S' : G), a < phi x < b ->
    N ((set_val S' : Hom E E) (gradphi x)) <=
      @euclidean_operator_norm R n n ((set_val S' : Hom E E) - set_val T)) ->
  compact B -> B `<=` W ->
  lambda (`]a, b[ `\` [set r | radon (allard_superlevel_varifold V phi r)]) = 0%E /\
  (UI `]a, b[ (fun r => slice V phi r B) <=
    allard_tilt_integral V T B + ((b - a) * fine (variation V B))%:E)%E.
Proof.
move=> open_W is_V radon_V ab continuous_phi open_O O_W level_O class_phi diff_phi grad_phi
  bound compact_B B_W.
have support_O : W `&` measure_support (varifold_weight (@allard_local_to_ambient R n k W V)) `&`
    [set x | a <= phi x <= b] `<=` O.
  by move=> x [[hW _] hab]; exact: level_O.
have [almost estimate] := h4102 W V a b phi O Dphi gradphi open_W is_V radon_V ab
  (fun x _ => continuous_phi x) open_O O_W support_O class_phi diff_phi grad_phi.
split; first exact: almost.
have borel_B : borel_set B.
  exact: closed_borel_set (compact_closed (@metric_hausdorff R X) compact_B).
have variation_measure := @allard_local_total_first_variation_is_measure R n k W V is_V.
have finite_B := radon_V B compact_B B_W.
have B0 : (0 <= variation V B)%E := measure_nonnegative variation_measure B.
apply: le_trans (estimate B borel_B B_W) _; apply: leeD.
- rewrite /allard_tilt_integral !allard_subset_upper_real.
  apply: (allard_subset_upper_mono_set (measure_pushforward_is_measure set_val is_V.1)).
  + by move=> z [].
  + move=> z [_ hab] /=; rewrite lee_fin; exact: bound.
  + by move=> z _; rewrite lee_fin; exact: hom_operator_norm_nonnegative.
- have le_const : (UI `]a, b[ (fun r => variation V (B `&` [set x | (r < phi x)%R])) <=
      UI `]a, b[ (fun _ => (fine (variation V B))%:E))%E.
    apply: (allard_subset_upper_mono (lebesgue_scalar_is_measure R))=> r _.
    rewrite fineK; last by rewrite ge0_fin_numE.
    by apply: (measure_mono variation_measure)=> x [].
  apply: le_trans le_const _.
  rewrite allard_lebesgue_interval_constant ?fine_ge0 //; last exact: ltW.
  by rewrite mulrC.
Qed.

Variables (T : G) (y0 : E).
Local Notation f := (allard_splitting_function T y0).
Local Notation g := (allard_splitting_gradient T y0).

(** Source for [allard_splitting_slices]: the application of 4.10(2) in
    the proof of Allard 6.1, p. 457, to f and to −f, for 0 < a < b and a
    compact subset B of W. Supporting lemma. *)
Lemma allard_splitting_slices (h4102 : allard_4_10_2_statement R n k)
    (V : set L -> \bar R) (a b : R) (B : set X) :
  open W -> @allard_local_varifold R n k W V -> radon V -> 0 < a -> a < b ->
  compact B -> B `<=` W ->
  [/\ lambda (`]a, b[ `\` [set r | radon (allard_superlevel_varifold V f r)]) = 0%E,
    lambda (`](- b), (- a)[ `\`
      [set r | radon (allard_superlevel_varifold V (fun x => (- f x)%R) r)]) = 0%E,
    (UI `]a, b[ (fun r => slice V f r B) <=
      allard_tilt_integral V T B + ((b - a) * fine (variation V B))%:E)%E &
    (UI `]a, b[ (fun r => slice V (fun x => (- f x)%R) (- r)%R B) <=
      allard_tilt_integral V T B + ((b - a) * fine (variation V B))%:E)%E].
Proof.
move=> open_W is_V radon_V a0 ab compact_B B_W.
pose O := W `&` [set x : X | 0 < f x].
have open_O : open O.
  by rewrite /O; apply: openI; [exact: open_W | exact: allard_splitting_positive_open].
have O_W : O `<=` W by move=> x [].
have O_pos : O `<=` [set x : X | 0 < f x] by move=> x [].
have continuous_f := @allard_splitting_continuous R n k T y0.
have continuous_negf : continuous ((fun x => - f x) : X -> S).
  apply: (@metric_fixed_lipschitz_continuous R X S _ 1 ler01)=> x z.
  rewrite real_line_metric_distanceE inner_metric_distanceE mul1r.
  have [lip1 lip2] := @allard_splitting_lipschitz R n k T y0 x z.
  apply: le_trans (le_trans _ lip1) lip2.
  by rewrite -normrN le_eqVlt; apply/orP; left; apply/eqP; congr `|_|; rewrite /=; lra.
have gradient_bound (x : X) (S' : G) : 0 < f x ->
    N ((set_val S' : Hom E E) (g x)) <=
      @euclidean_operator_norm R n n ((set_val S' : Hom E E) - set_val T).
  by move=> hx; exact: allard_splitting_gradient_bound.
have level_f : W `&` [set x | a <= f x <= b] `<=` O.
  by move=> x [hW /andP [hax _]]; split=> //; exact: lt_le_trans a0 hax.
have [almost_f bound_f] := @allard_slice_integral_bound h4102 V T f
  (allard_splitting_differential T y0) g O a b B open_W is_V radon_V ab continuous_f open_O O_W
  level_f
  (allard_splitting_smooth open_O O_pos)
  (fun x hx => allard_splitting_has_differential open_O O_pos hx)
  (fun x hx => allard_splitting_gradient_spec (O_pos x hx))
  (fun x S' hab => gradient_bound x S' (lt_trans a0 (proj1 (andP hab)))) compact_B B_W.
have nab : - b < - a by rewrite ltrN2.
have neg_level x : - b <= - f x <= - a -> 0 < f x.
  by move=> /andP [_ h]; rewrite lerN2 in h; exact: lt_le_trans a0 h.
have level_negf : W `&` [set x | - b <= - f x <= - a] `<=` O.
  by move=> x [hW hab]; split=> //; exact: neg_level x hab.
have neg_gradient_bound (x : X) (S' : G) : - b < - f x < - a ->
    N ((set_val S' : Hom E E) (- g x)) <=
      @euclidean_operator_norm R n n ((set_val S' : Hom E E) - set_val T).
  move=> /andP [_ h]; rewrite ltrN2 in h.
  by rewrite linearN (inner_normN P); exact: gradient_bound (lt_trans a0 h).
have [almost_negf bound_negf] := @allard_slice_integral_bound h4102 V T
  (fun x => - f x) (fun x => (-1 : R) *: allard_splitting_differential T y0 x) (fun x => - g x)
  O (- b) (- a) B open_W is_V radon_V nab continuous_negf open_O O_W
  level_negf
  (allard_splitting_neg_smooth open_O O_pos)
  (fun x hx => allard_splitting_neg_has_differential open_O O_pos hx)
  (fun x hx => allard_splitting_neg_gradient_spec (O_pos x hx))
  neg_gradient_bound compact_B B_W.
have ba : - a - - b = b - a by rewrite opprK addrC.
rewrite ba in bound_negf; split=> //.
by rewrite (allard_lebesgue_reflection a b (fun r => slice V (fun x => - f x) r B)).
Qed.

End AllardSplittingSlices.
