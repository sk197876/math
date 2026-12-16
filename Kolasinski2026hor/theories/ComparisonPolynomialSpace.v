(** Kolasiński, Lemma 10.16(a), integral alternative. The symmetric
    forms through the chosen degree give a finite-dimensional space
    of polynomial maps, with linear evaluation at every point. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm RealNormUP HilbertFormCompactness
  Hom Bilinear ModuleQuotient SubspaceCarrier FiniteCoordinates LinearBasis FiniteIndependence IndependentMap
  FiniteDimension FiniteBasisComparison BoundedIndependentBasis OrthonormalFamilies
  Graded GradedSums GradedDegree HomogeneousHom BoundedHom SymmetricGrading SymmetricForms SymmetricFormSum SymmetricPolynomialEvaluation
  SymmetricPolynomialInjectivity PolynomialFunctions PolynomialRepresentations FiniteInnerSymmetricFormBounds.
From Allard Require Import AllardOrthogonalProjectors.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonPolynomialSpace.
Variables (R : realType) (m l b : nat).
Local Notation E n := (R_n R n).
Local Notation S := ([the lmodType R of S_star (E m) (E l)]).
Local Notation G := (S_star_grading (E m) (E l)).

Definition mk2_comparison_polynomial_subspace : subspace S.
Proof.
apply: (@Subspace R S (fun f => grade_bounded G f b)).
- exact: (grade_bounded_mono (leq0n b) (grade_bounded0 G)).
- by move=> f g; exact: grade_boundedD.
by move=> a f; exact: grade_boundedZ.
Defined.

Local Notation P := (subspace_space mk2_comparison_polynomial_subspace).
Local Notation forms := (@subspace_inclusion R S mk2_comparison_polynomial_subspace).

Lemma mk2_comparison_polynomial_lift (f : PolynomialFunction (E m) (E l)) :
  (polynomial_degree f < b)%N -> exists p : P, polynomial_from_forms (forms p) = f.
Proof.
move=> degree.
have bound := grade_bounded_mono degree (@GradedDegree.graded_degree_bound R S G (polynomial_to_forms f)).
exists (@subspace_lift R S mk2_comparison_polynomial_subspace (polynomial_to_forms f) bound).
exact: polynomial_to_formsK.
Qed.

Definition mk2_comparison_polynomial_eval (x : E m) : Hom P (E l).
Proof.
apply: (@HomMap R P (E l) (fun p => symmetric_polynomial_value (forms p) x)).
apply/asboolP=> a p q.
by rewrite !linearP /=.
Defined.

Lemma mk2_comparison_polynomial_finite_basis : exists d (e : 'I_d -> P), is_basis e.
Proof.
pose I : finType := Finite.clone {i : 'I_b & ({ffun 'I_i -> 'I_m} * 'I_l)%type} _.
pose c (p : P) (t : I) :=
  sform_component (tag t) (forms p) [tuple @coordinate_basis R m ((tagged t).1 j) | j < tag t] (tagged t).2.
pose f (p : P) : coordinate_space R #|I| := [ffun j : 'I_#|I| => c p (enum_val j)].
have linear_f : linear f.
  move=> a p q; apply/ffunP=> j.
  by rewrite /f !ffunE /c !linearP sform_addE sform_scaleE !ffunE.
pose L := @HomMap R P (coordinate_space R #|I|) f (introT (asboolP _) linear_f).
have injection : injective L.
  move=> p q equal.
  have equal_coordinates t : c p t = c q t.
    have at_t := congr1 (fun v : coordinate_space R #|I| => v (enum_rank t)) equal.
    by move: at_t; rewrite /L /= /f !ffunE enum_rankK.
  have components i (hi : (i < b)%N) : sform_component i (forms p) = sform_component i (forms q).
    apply: sform_ext=> u.
    pose psi := sform_component i (forms p) - sform_component i (forms q).
    have difference (v : i.-tuple (E m)) : psi v = sform_component i (forms p) v-sform_component i (forms q) v by [].
    have tuples (a : {ffun 'I_i -> 'I_m}) : psi [tuple @coordinate_basis R m (a j) | j < i] = 0.
      apply/eqP; rewrite difference subr_eq0; apply/eqP/ffunP=> j.
      exact: (equal_coordinates (@Tagged 'I_b (Ordinal hi)
        (fun s => ({ffun 'I_s -> 'I_m} * 'I_l)%type) (a,j))).
    pose IP := @euclidean_inner_productP R m.
    pose JP := @euclidean_inner_productP R l.
    have estimate := @finite_inner_symmetric_form_coordinate_bound R (E m) (E l) _ IP
      (inner_norm JP) (inner_norm_real_norm JP).1 m (@coordinate_basis R m) (@coordinate_basisP R m)
      (@coordinate_basis_orthonormal R m) i psi (fun j => tnth u j).
    have same : [tuple tnth u j | j < i] = u by apply: eq_from_tnth=> j; rewrite tnth_mktuple.
    rewrite same in estimate.
    have sum0 : (\sum_(a : {ffun 'I_i -> 'I_m}) (\prod_(j<i) inner_norm IP (@coordinate_basis R m (a j))) *
      inner_norm JP (psi [tuple @coordinate_basis R m (a j) | j < i])) = 0.
      by apply: big1=> a _; rewrite tuples inner_norm0 mulr0.
    rewrite sum0 mul0r in estimate.
    have psi0 : psi u = 0.
      apply: (inner_norm_real_norm JP).2; apply/eqP; rewrite eq_le estimate.
      exact: inner_norm_nonnegative.
    by apply/eqP; rewrite -subr_eq0 -difference psi0.
  apply: subspace_val_injective.
  change (forms p = forms q); apply: (@symmetric_polynomial_injective R (@pchar_num R) (E m) (E l)).
  apply: funext=> x.
  rewrite (@symmetric_polynomial_value_bound R (E m) (E l) (forms p) b x (subspace_valP p))
    (@symmetric_polynomial_value_bound R (E m) (E l) (forms q) b x (subspace_valP q)).
  by apply: eq_bigr=> i _; rewrite (components i (ltn_ord i)).
have bound q (e : 'I_q -> P) (independent : finite_independent e) : (q <= #|I|)%N.
  have images := @finite_independent_map R (Finite.clone 'I_q _) P (coordinate_space R #|I|)
    (hom_as_linear L) e injection independent.
  have dimension := @finite_independent_dimension R (finite_basis_vect (@coordinate_basisP R #|I|)) q
    (fun j => L (e j)) images.
  by rewrite finite_basis_dimension card_ord in dimension.
have [d [e [basis _]]] := @bounded_independent_basis R P #|I| bound.
by exists d,e.
Qed.

End ComparisonPolynomialSpace.
