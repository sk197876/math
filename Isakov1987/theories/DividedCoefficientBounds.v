(** Isakov (1987), proof of Theorem 1, p. 283. Convert the
    estimates for the finitely many divided coefficients into a
    uniform estimate in the operator norm of the Taylor form. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  EuclideanLebesgueHaar FiniteCoordinates RealNormUP HilbertFormCompactness Hom HomogeneousHom SymmetricForms SymmetricFormExtension
  SymmetricMultiIndices SymmetricIndexBounds SymmetricDividedMonomials SymmetricMonomialTuples
  SymmetricMonomials SymmetricCoordinateDualBasis SymmetricFormCoordinateExpansion FiniteInnerSymmetricFormBounds
  SymmetricOperatorNormUP SymmetricOperatorNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DividedCoefficientBounds.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation e := (@coordinate_basis R n).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation seminorm d := (inner_norm_real_norm (IP d)).1.
Local Notation ON := (symmetric_operator_norm (seminorm n) (N m)).

Lemma isakov_1_vector_coefficient_bound (v : Y) (b : R) :
  (forall p, `|v p| <= b) -> N m v <= m%:R*b.
Proof.
move=> bound.
rewrite -inner_norm_topologyE; apply: le_trans (euclidean_norm_coordinate_sum v) _.
have summed : \sum_(p : 'I_m) `|v p| <= \sum_(p : 'I_m) b.
  by apply: ler_sum=> p _; exact: bound.
apply: le_trans summed _.
by rewrite sumr_const card_ord mulr_natl.
Qed.

Theorem isakov_1_divided_coefficient_operator_bound (i : nat) :
  exists C : R, 0 <= C /\ forall (f : S_m E Y i) (b : R),
    (forall a : symmetric_indices n i,
      N m (sform_homogeneous f (symmetric_divided_monomial e (symmetric_indices_unbound a))) <= b) ->
    (ON f <= (C*b)%:E)%E.
Proof.
pose phi (a : symmetric_indices n i) := symmetric_coordinate_basis_form (@coordinate_basisP R n) i a.
have [B bounds] := choice (fun a => @finite_inner_symmetric_form_bounded R E R^o
  (@euclidean_inner_product R n) (IP n) (fun u : R^o => `|u|) (@scalar_absolute_value_norm R).1
  n e (@coordinate_basisP R n) i (phi a)).
exists (\sum_(a : symmetric_indices n i) B a); split.
  by apply: sumr_ge0=> a _; exact: (bounds a).1.
move=> f b bound.
apply/symmetric_operator_norm_bound=> t unit_t.
pose w (a : symmetric_indices n i) := sform_homogeneous f (symmetric_divided_monomial e (symmetric_indices_unbound a)).
have expansion : f t = \sum_(a : symmetric_indices n i) (phi a t : R)*:w a.
  rewrite (symmetric_form_coordinate_expansion (@pchar_num R) (@coordinate_basisP R n)).
  apply: eq_bigr=> a _.
  have evaluated : w a = ((symmetric_multi_factorial (symmetric_indices_unbound a))%:R)^-1 *:
      f (symmetric_monomial_tuple e a).
    rewrite /w /symmetric_divided_monomial -(hom_as_linearE (sform_homogeneous f)) linearZ.
    by rewrite (hom_as_linearE (sform_homogeneous f)) symmetric_monomial_form_value.
  by rewrite evaluated !scalerA mulrC.
have abs_phi a : `|phi a t| <= B a.
  have product_at_most_one : (\prod_(j < i) N n (tnth t j)) <= 1.
    apply: prodr_ile1=> j _.
    by apply/andP; split; [exact: inner_norm_nonnegative | exact: unit_t].
  apply: le_trans ((bounds a).2 t) _.
  rewrite -[leRHS]mulr1.
  exact: (@ler_wpM2l R (B a) (bounds a).1 _ _ product_at_most_one).
rewrite expansion; apply: le_trans (real_seminorm_sum (seminorm m) _) _.
rewrite mulr_suml; apply: ler_sum=> a _.
rewrite inner_normZ.
apply: le_trans (@ler_wpM2r R _ (inner_norm_nonnegative (IP m) _) _ _ (abs_phi a)) _.
exact: (@ler_wpM2l R _ (bounds a).1 _ _ (bound a)).
Qed.

End DividedCoefficientBounds.
