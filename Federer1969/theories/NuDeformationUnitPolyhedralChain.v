(** Federer (1969), 4.2.26, p. 431. The affine
    homotopy of a nonsingular ordinary integral
    polyhedral lift is an integral polyhedral chain. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces
  CurrentAboveDimension CurrentSupportGeometry PolyhedralCurrentUnion
  CubicalRetraction CubicalRetractionSymmetry DeformationTheoremDecomposition
  DeformationTheoremPolyhedral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitPolyhedralChain.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation poly p := (@is_integral_polyhedral_current R h2 n p Full hFull).
Variable p : nat.
Variable a : X.
Variable P : C p.

(** Source for [nu_deformation_unit_polyhedral_chain]:
    each affine step on an integral polyhedral current
    missing the singular set is integral polyhedral,
    Federer 4.2.9(8), (9), p. 407. The conclusion
    applies to the polyhedral lifts in 4.2.26, p. 431. *)
Lemma nu_deformation_unit_polyhedral_chain :
  (p <= n)%N -> @cubical_unit_cube R n a -> poly p P ->
  (forall x, spt p P x -> 0 < @cubical_retraction_weight R n p (x + a)) ->
  poly p.+1 (@deformation_chain R h2 n p a p P).
Proof.
move=> hp ha hP hPos.
have [hpn|hnp] := ltnP p n; last first.
  have hAbove : (n < p.+1)%N by rewrite ltnS.
  rewrite (@current_above_dimension R h2 n p.+1 hAbove Full hFull
    (@deformation_chain R h2 n p a p P)).
  exact: integral_polyhedral_union_zero.
have hReal := integral_polyhedral_union_is_polyhedral hP.
rewrite /deformation_chain big_seq_cond.
apply: big_ind=> [|S T hS hT|i /andP [hi _]].
- exact: integral_polyhedral_union_zero.
- exact: integral_polyhedral_union_add.
rewrite mem_index_iota in hi.
move/andP: hi=> [hpi hin].
exact: (@deformation_step_polyhedral R h2 n p i a P hpn hpi hin ha hReal
  hPos).2 hP.
Qed.
End NuDeformationUnitPolyhedralChain.
