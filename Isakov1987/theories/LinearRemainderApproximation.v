(** Isakov (1987), Section 3, p. 285, linear modulus. The values
    of an approximate Lipschitz jet of order r agree up to an
    arbitrarily small measure error with a global C^(r+1) function.
    This is the consequence used for higher order rectifiability. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm FiniteCoordinates Hom
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner HilbertFormCompactness MeasureUP MeasureBasic
  MeasureSplit MeasureRestriction MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP RadonBorelRegularity
  RadonCompactApproximation ExtendedRealBounds MetricDensities SymmetricMultiIndices SymmetricIndexBounds
  SymmetricMonomialTuples ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherUP
  NormHigherDifferentialUP NormHigherSymmetricFormUP PolynomialTaylor LusinClassApproximation
  PartialFunctionUP PartialFunctionBasic.
From Isakov1987 Require Import ApproximateJet ApproximateLipschitzJet CompactApproximateJet CompactDensityPoints
  PolynomialJet UniformLinearRemainder LinearWhitneyCondition LinearWhitneyExtension.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LinearRemainderApproximation.
Variables (R : realType) (n m r : nat).
Local Notation E := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation LM := (@euclidean_lebesgue_is_measure R n).
Local Notation LR := (@euclidean_lebesgue_radon R n).
Local Notation Z i := (@ContinuousMultilinear.space R i E Y (N n) (N m) (hN n) (hN m)).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i E Y (N n) (N m) (hN n) (hN m)).
Local Notation ZN i := (@ContinuousMultilinear.norm R i E Y (N n) (N m) (hN n) (hN m)).
Local Notation hZ i := (ContinuousMultilinear.laws i (hN n) (hN m)).
Local Notation M := (symmetric_multi_index n).
Local Notation zero := (symmetric_multi_zero n).
Variables (A : set X) (f : M -> E -> Y).
Local Notation g := (@isakov_1_extended_coefficients R n m r A f).
Local Notation P := (@isakov_1_jet_polynomial R n m r g).
Local Notation T h := (@isakov_1_taylor_polynomial R n m r h zero).
Local Notation bad h x b := ((A `\` [set x]) `&` [set y : X | b < N m (h zero y-T h x y)/(N n (y-x))^+r.+1]).

Theorem isakov_1987_linear_remainder_value_approximation (epsilon : R) :
  measure_measurable L A -> (L A < +oo)%E ->
  @isakov_1987_approximate_linear_remainder_jet R n m r A f -> 0 < epsilon ->
  exists u : E -> Y,
    norm_class_higher (N n) (N m) (fun i => ev i) (fun i => ZN i) setT u r.+1 /\
    (L (A `\` [set x : X | f zero x = u x]) < epsilon%:E)%E.
Proof.
move=> measured_A finite_A linear eps0.
have approx := isakov_2_linear_remainder_order_reduction linear.
have eighth0 : 0 < epsilon/8 by rewrite divr_gt0 ?ltr0n.
have quarter0 : 0 < epsilon/4 by rewrite divr_gt0 ?ltr0n.
have half0 : 0 < epsilon/2 by rewrite divr_gt0 ?ltr0n.
have eighths : epsilon/8+epsilon/8 = epsilon/4 by field.
have quarters : epsilon/4+epsilon/4 = epsilon/2 by field.
have [C [compact_C C_A loss_C continuous_C _]] :=
  @isakov_1_compact_approximate_jet R n m r A f (epsilon/8) measured_A finite_A approx eighth0.
have closed_C := compact_closed (radon_hausdorff LR) compact_C.
have measured_C := @radon_compact_measurable R X L LM LR C compact_C.
have [D [D_C measured_D mass_D density_D]] := @isakov_1_compact_density_points R n C compact_C.
have [eta [eta0 whitney]] := @isakov_2_uniform_linear_whitney_condition R n m r C g.
have fin S : S `<=` A -> L S \is a fin_num.
  move=> S_A; rewrite ge0_fin_numE; last exact: (@measure_nonnegative R X L LM S).
  exact: le_lt_trans (measure_mono LM S_A) finite_A.
have add_mass S : measure_measurable L S -> S `<=` A -> fine (L A) = fine (L S)+fine (L (A `\` S)).
  move=> measured_S S_A.
  have split_A := measured_S A.
  have difference_A : A `\` S `<=` A by move=> x [].
  rewrite (setIidr S_A) in split_A.
  by rewrite split_A (fineD (fin _ S_A) (fin _ difference_A)).
pose cutoff := fine (L A)-epsilon/4.
have cutoff_small : (cutoff%:E < L D < +oo)%E.
  rewrite mass_D; apply/andP; split.
  - have subset_difference : A `\` C `<=` A by move=> x [].
    rewrite -(fineK (fin _ C_A)) lte_fin /cutoff (add_mass C measured_C C_A).
    have loss := loss_C.
    rewrite -(fineK (fin _ subset_difference)) lte_fin in loss.
    by rewrite -eighths; lra.
  - exact: le_lt_trans (measure_mono LM C_A) finite_A.
have zero_degree : (symmetric_multi_degree zero <= r)%N by rewrite symmetric_multi_degree_zero.
have value_agrees y (Ay : A y) : g zero y = f zero y :=
  @isakov_1_extended_coefficients_agree R n m r A f zero y zero_degree Ay.
have taylor_agrees x y (Ax : A x) : T g x y = T f x y :=
  @isakov_1_taylor_agrees_on_domain R n m r A f zero x y Ax.
have linear_D : measure_almost_everywhere_on L D [set x | exists b : R, 0 < b /\
    partial_function_graph (metric_density n (measure_restrict L (bad g x b))) x 0%E].
  have [_ original] := linear.
  apply: (measure_null_subset LM _ original)=> x [Dx failed]; split; first exact: C_A x (D_C x Dx).
  move=> [b [b0 density]].
  have Ax := C_A x (D_C x Dx).
  have equal : bad g x b = bad f x b.
    apply/seteqP; split.
    - move=> y [[Ay different] above]; split; first exact: (conj Ay different).
      by move: above; rewrite /mkset (value_agrees y Ay) (taylor_agrees x y Ax).
    - move=> y [[Ay different] above]; split; first exact: (conj Ay different).
      by rewrite /mkset (value_agrees y Ay) (taylor_agrees x y Ax).
  refine (failed (ex_intro _ b (conj b0 _))).
  by rewrite equal.
have [F [b [radius [measured_F F_D large_F [b0 r0] uniform]]]] :=
  @isakov_2_uniform_linear_remainder R n m r A C D g eta cutoff%:E eta0 closed_C measured_D cutoff_small
    D_C C_A continuous_C density_D linear_D.
have F_C := subset_trans F_D D_C.
have F_A := subset_trans F_C C_A.
have finite_F := le_lt_trans (measure_mono LM F_A) finite_A.
have [K [compact_K [K_F loss_F]]] := @radon_compact_approximation R X L LM LR F (epsilon/8)
  measured_F finite_F eighth0.
have K_A := subset_trans K_F F_A.
have loss_K : (L (A `\` K) < (epsilon/2)%:E)%E.
  have complement_F : A `\` F `<=` A by move=> x [].
  have loss : (L (A `\` F) <= (epsilon/4)%:E)%E.
    rewrite -(fineK (fin _ complement_F)) lee_fin.
    rewrite -(fineK (fin _ F_A)) lte_fin /cutoff (add_mass F measured_F F_A) in large_F.
    lra.
  have cover : A `\` K `<=` (A `\` F) `|` (F `\` K).
    by move=> x [Ax outside]; case: (pselect (F x))=> Fx; [right|left]; split.
  apply: le_lt_trans (@measure_binary_cover R X L LM _ _ _ cover) _.
  apply: le_lt_trans (leeD loss (ltW loss_F)) _.
  by rewrite -EFinD lte_fin -quarters -{1}eighths; lra.
have [jet_K [B' [B0 linear_estimate]]] := whitney F b radius F_C b0 r0 uniform K compact_K K_F.
have [u [smooth forms growth]] := @isakov_2_whitney_extension_with_top_growth R n Y (N m) (hN m) (fun i => Z i)
  (fun i => ev i) (fun i => ZN i) (fun i => hZ i) r K P B' radius jet_K B0 r0 linear_estimate.
have [v [smooth_v error_v]] := @federer_3_1_15 R n m (fun i => Z i) (fun i => ev i) (fun i => ZN i)
  (fun i => hZ i) r K setT u smooth (subsetT _) (fun x Kx z hu =>
    ltac:(have [c [rho [rho0 estimate]]] := growth x Kx z hu; exists c, rho; split=> // y w _; exact: estimate y w)) (epsilon/2) half0.
have agrees x : K x -> f zero x = u x.
  move=> Kx; have [z [[_ value] evaluation]] := forms x Kx 0%N (leq0n r).
  have args : [tuple [ffun _ : 'I_0 => (0:E)] i | i < 0] = [tuple of [::]].
    apply: eq_from_tnth=> i; by have impossible := ltn_ord i; rewrite ltn0 in impossible.
  pose a0 : symmetric_degree_indices n 0 := Sub zero (introT eqP (@symmetric_multi_degree_zero n)).
  pose a := symmetric_indices_bound a0.
  have unbound : symmetric_indices_unbound a = zero := congr1 val (symmetric_indices_boundK a0).
  have tau : symmetric_monomial_tuple (@coordinate_basis R n) a = [tuple of [::]].
    apply: eq_from_tnth=> i; by have impossible := ltn_ord i; rewrite ltn0 in impossible.
  have result := evaluation [ffun _ : 'I_0 => (0:E)].
  pose i0 : 'I_r.+1 := @Ordinal r.+1 0%N (ltn0Sn r).
  have coefficient : polynomial_taylor_coefficient (P x) 0 x = @isakov_1_coefficient_form R n m g x 0 :=
    @isakov_1_jet_polynomial_at_centre R n m r g x i0.
  move: result; rewrite value args -tau coefficient isakov_1_coefficient_form_tuple unbound.
  rewrite (value_agrees x (K_A x Kx))=> equal.
  exact: esym equal.
exists v; split=> //.
have cover : A `\` [set x : X | f zero x = v x] `<=` (A `\` K) `|` (K `\` [set x : X | u x = v x]).
  move=> x [Ax different]; case: (pselect (K x))=> Kx; last by left.
  right; split=> // equal; apply: different.
  change (f zero x = v x).
  change (u x = v x) in equal.
  by rewrite (agrees x Kx).
apply: le_lt_trans (@measure_binary_cover R X L LM _ _ _ cover) _.
have E_K : (K `\` [set x : X | u x = v x]) `<=` A by move=> x [Kx _]; exact: K_A.
have sum := lte_leD (fin _ E_K) loss_K (ltW error_v).
by rewrite -EFinD -splitr in sum.
Qed.

End LinearRemainderApproximation.
