(** Isakov (1987), Theorem 1, pp. 280–283. A finite approximate
    jet on a set of finite measure is the restriction of a C^r jet
    on compact subsets with arbitrarily small measure loss. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm FiniteCoordinates Hom
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner HilbertFormCompactness MeasureUP MeasureBasic MeasureSplit MeasureRestriction
  RadonMeasureUP RadonBorelRegularity RadonCompactApproximation ExtendedRealBounds
  MetricDensities SymmetricMultiIndices SymmetricIndexBounds SymmetricMonomialTuples
  ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherUP NormHigherDifferentialUP
  NormHigherSymmetricFormUP PolynomialTaylor WhitneyModulusUP WhitneyExtension.
From Isakov1987 Require Import ApproximateJet CompactApproximateJet CompactDensityPoints UniformTaylorGoodSet
  PolynomialJet JetWhitneyCondition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FiniteJetExtension.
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
Variables (A : set X) (f : M -> E -> Y).
Local Notation g := (@isakov_1_extended_coefficients R n m r A f).
Local Notation P := (@isakov_1_jet_polynomial R n m r g).

(** The compact-set step of Theorem 1. The finite Taylor families
    satisfy Whitney's conditions before the extension is applied. *)
Theorem isakov_1987_theorem_1_compact_whitney_jet (epsilon : R) :
  measure_measurable L A -> (L A < +oo)%E ->
  @isakov_1_jet_approximately_differentiable R n m r A f -> 0 < epsilon ->
  exists K : set X,
    [ /\ compact K, K `<=` A, (L (A `\` K) < epsilon%:E)%E &
      is_whitney_jet_family (N m) r P K ].
Proof.
move=> measured_A finite_A approx eps0.
have quarter0 : 0 < epsilon/4 by rewrite divr_gt0 ?ltr0n.
have two_quarters : epsilon/4+epsilon/4 = epsilon/2 by field.
have [C [compact_C C_A loss_C continuous_C approximation_C]] :=
  @isakov_1_compact_approximate_jet R n m r A f (epsilon/4) measured_A finite_A approx quarter0.
have closed_C := compact_closed (radon_hausdorff LR) compact_C.
have measured_C := @radon_compact_measurable R X L LM LR C compact_C.
have [D [D_C measured_D mass_D density_D]] := @isakov_1_compact_density_points R n C compact_C.
have [eta [eta0 whitney]] := @isakov_1_uniform_sets_whitney_condition R n m r C g.
have fin S : S `<=` A -> L S \is a fin_num.
  move=> S_A; rewrite ge0_fin_numE; last exact: (@measure_nonnegative R X L LM S).
  exact: le_lt_trans (measure_mono LM S_A) finite_A.
have add_mass S : measure_measurable L S -> S `<=` A -> fine (L A) = fine (L S)+fine (L (A `\` S)).
  move=> measured_S S_A.
  have split_A := measured_S A.
  have difference_A : A `\` S `<=` A by move=> x [].
  rewrite (setIidr S_A) in split_A.
  by rewrite split_A (fineD (fin _ S_A) (fin _ difference_A)).
pose cutoff_mass := fine (L A)-epsilon/2.
have cutoff_small : (cutoff_mass%:E < L D < +oo)%E.
  rewrite mass_D; apply/andP; split.
  - have subset_difference : A `\` C `<=` A by move=> x [].
    rewrite -(fineK (fin _ C_A)) lte_fin /cutoff_mass (add_mass C measured_C C_A).
    have loss := loss_C.
    rewrite -(fineK (fin _ subset_difference)) lte_fin in loss.
    by rewrite -two_quarters; lra.
  - exact: le_lt_trans (measure_mono LM C_A) finite_A.
have [F [cutoff [measured_F F_D large_F _ uniform]]] :=
  @isakov_1_uniform_taylor_good_set R n m r A C D g eta cutoff_mass%:E eta0 closed_C measured_D cutoff_small
    D_C C_A continuous_C density_D (fun x e Dx e0 => approximation_C x (D_C x Dx) e e0).
have F_C := subset_trans F_D D_C.
have F_A := subset_trans F_C C_A.
have finite_F := le_lt_trans (measure_mono LM F_A) finite_A.
have [K [compact_K [K_F loss_F]]] := @radon_compact_approximation R X L LM LR F (epsilon/4)
  measured_F finite_F quarter0.
have K_A := subset_trans K_F F_A.
have jet_K := whitney F cutoff F_C (fun j x t Fx => uniform j x Fx t) K compact_K K_F.
exists K; split=> //.
have complement_F : A `\` F `<=` A by move=> x [].
have loss : (L (A `\` F) <= (epsilon/2)%:E)%E.
  rewrite -(fineK (fin _ complement_F)) lee_fin.
  rewrite -(fineK (fin _ F_A)) lee_fin /cutoff_mass (add_mass F measured_F F_A) in large_F.
  lra.
have cover : A `\` K `<=` (A `\` F) `|` (F `\` K).
  by move=> x [Ax outside]; case: (pselect (F x))=> Fx; [right|left]; split.
apply: le_lt_trans (@measure_binary_cover R X L LM _ _ _ cover) _.
apply: le_lt_trans (leeD loss (ltW loss_F)) _.
by rewrite -EFinD lte_fin -two_quarters; lra.
Qed.

(** The extension implication of Theorem 1, including the
    original values of all coordinate derivatives on the compact set. *)
Theorem isakov_1987_theorem_1_extension (epsilon : R) :
  measure_measurable L A -> (L A < +oo)%E ->
  @isakov_1_jet_approximately_differentiable R n m r A f -> 0 < epsilon ->
  exists (K : set X) (u : E -> Y),
    [ /\ compact K, K `<=` A, (L (A `\` K) < epsilon%:E)%E,
      norm_class_higher (N n) (N m) (fun i => ev i) (fun i => ZN i) setT u r &
      forall x, K x -> forall i, (i <= r)%N ->
        exists z : Z i,
          has_norm_higher_differential (N n) (fun j => ev j) (fun j => ZN j) setT u i x z /\
          forall a : symmetric_indices n i,
            ev i [ffun j => tnth (symmetric_monomial_tuple (@coordinate_basis R n) a) j] z =
              f (symmetric_indices_unbound a) x ].
Proof.
move=> measured_A finite_A approx positive.
have [K [compact_K K_A loss jet_K]] :=
  isakov_1987_theorem_1_compact_whitney_jet measured_A finite_A approx positive.
have [u [smooth extension]] := @federer_3_1_14 R n Y (N m) (hN m) (fun i => Z i)
  (fun i => ev i) (fun i => ZN i) (fun i => hZ i) r K P jet_K.
exists K, u; split=> // x Kx i ir.
  have [z [diff form]] := extension x Kx i ir.
  exists z; split=> // a.
  have tuple_eq : [tuple [ffun j => tnth (symmetric_monomial_tuple (@coordinate_basis R n) a) j] h | h < i] =
      symmetric_monomial_tuple (@coordinate_basis R n) a.
    by apply: eq_from_tnth=> h; rewrite tnth_mktuple ffunE.
  pose j : 'I_r.+1 := @Ordinal r.+1 i (ltac:(by rewrite ltnS)).
  have at_x : polynomial_taylor_coefficient (P x) i x = @isakov_1_coefficient_form R n m g x i.
    exact: (@isakov_1_jet_polynomial_at_centre R n m r g x j).
  rewrite form tuple_eq at_x isakov_1_coefficient_form_tuple.
  by apply: isakov_1_extended_coefficients_agree; [rewrite symmetric_indices_unbound_degree|exact: K_A x Kx].
Qed.

Corollary isakov_1987_theorem_1_agreement (epsilon : R) :
  measure_measurable L A -> (L A < +oo)%E ->
  @isakov_1_jet_approximately_differentiable R n m r A f -> 0 < epsilon ->
  exists (K : set X) (u : E -> Y),
    [ /\ compact K, K `<=` A, (L (A `\` K) < epsilon%:E)%E,
      norm_class_higher (N n) (N m) (fun i => ev i) (fun i => ZN i) setT u r &
      forall x, K x -> u x = f (symmetric_multi_zero n) x ].
Proof.
move=> measured_A finite_A approx positive.
have [K [u [compact_K included error smooth extension]]] :=
  isakov_1987_theorem_1_extension measured_A finite_A approx positive.
exists K, u; split=> // x Kx.
have [z [[_ value] coordinates]] := extension x Kx 0%N (leq0n r).
pose a0 : symmetric_degree_indices n 0 := Sub (symmetric_multi_zero n)
  (introT eqP (@symmetric_multi_degree_zero n)).
pose a := symmetric_indices_bound a0.
have unbound : symmetric_indices_unbound a = symmetric_multi_zero n.
  exact: (congr1 val (symmetric_indices_boundK a0)).
have args : [ffun j : 'I_0 => tnth (symmetric_monomial_tuple (@coordinate_basis R n) a) j] =
    [ffun _ : 'I_0 => (0:E)].
  apply/ffunP=> j.
  by have impossible := ltn_ord j; rewrite ltn0 in impossible.
by move: (coordinates a); rewrite args value unbound.
Qed.

End FiniteJetExtension.
