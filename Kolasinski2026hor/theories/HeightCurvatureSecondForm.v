(** MK2, Remark 4.2. The unit evaluations of the derivative
    of the tangent projector give the supremum of the norms
    of the second fundamental forms. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP EuclideanHomOperator FiniteCoordinates
  HomSpaceTopology ModuleQuotient GrassmannSubspaces SubspaceCarrier GrassmannHomogeneousSpace NormOperatorNorm NormOperatorNormUP EuclideanSubmanifoldUP
  TangentConeUP PartialFunctionUP.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector.
From KolasinskiMenne2017 Require Import SecondFundamentalFormProjector SecondFormNorm.
From MK2 Require Import HeightCurvatureBound ShapeOperatorContraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightCurvatureSecondForm.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation GN := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation Tan M z := (norm_tangent_cone N M z).
Local Notation kappa := (@mk2_height_curvature_bound R n m).
Local Notation dtau := (@mk2_height_tangent_projector_differential R n m).
Local Notation isForm M x := (@is_local_second_fundamental_form R n M x).

Definition mk2_height_second_form_bound (M : set X) : \bar R :=
  ereal_sup [set r | r = 0%E \/
    exists x B, M x /\ isForm M x B /\ r = mk2_second_fundamental_form_norm (Tan M x) B].

Lemma height_projector_fixed (M : set X) x u :
  @is_euclidean_submanifold R n m 2 M -> M x -> Tan M x u -> tau M x u = u.
Proof.
move=> hM hx hu.
have [_ [W [hW [hRange hPperp]]]] :=
  @allard_finite_tangent_projector_specification R n m M 2%N x (ltac:(by [])) hM hx.
have huW : grassmann_val W u by rewrite -hW.
have he := @grassmann_perpendicular_member_zero R X P hP m W _
  (subspace_sub huW (hRange u)) (fun w hw=>@hPperp u w hw).
apply/eqP; move/eqP: he; by rewrite subr_eq0 eq_sym.
Qed.

Theorem mk2_4_2_curvature_second_form (M : set X) :
  @is_euclidean_submanifold R n m 2 M -> kappa M = mk2_height_second_form_bound M.
Proof.
move=> hM.
apply/eqP; rewrite eq_le; apply/andP; split.
- apply: ge_ereal_sup=> c [->|[x [u [v [d [L [hx [hu [huN [hvN [hd [hL ->]]]]]]]]]]]].
  + apply: ereal_sup_ubound; by left.
  + have [B hB] := @allard_2_5_1_local_second_fundamental_form R n m M x hM hx.
    have [e [D [hD [he [hDval [_ [_ hNorm]]]]]]] :=
      @kolasinski_menne_2017_3_1 R n m M x B hM hx hB.
    have hde : d = e := partial_function_single_valued hd he.
    have hProj := height_projector_fixed hM hx hu.
    have hDu := hDval u; rewrite hProj -hde in hDu.
    have -> : L = D u := partial_function_single_valued hL hDu.
    have hSup : (km_3_1_second_form_norm (Tan M x) B <= mk2_height_second_form_bound M)%E.
      apply: ereal_sup_ubound; right; by exists x,B.
    apply: le_trans _ hSup.
    rewrite hNorm lee_fin.
    have hb := @hom_operator_norm_bound R X X P P hP hP n
      (@coordinate_basis R n) (@coordinate_basisP R n) (D u) v.
    have hDuB := norm_operator_bound (norm_operator_norm_specification GN GO hD) u.
    by rewrite hvN mulr1 in hb; rewrite huN mulr1 in hDuB; exact: le_trans hb hDuB.
- apply: ge_ereal_sup=> c [->|[x [B [hx [hB ->]]]]]; first exact: mk2_height_curvature_nonnegative.
  have [d [D [hD [hd [hDval [hEq _]]]]]] :=
    @kolasinski_menne_2017_3_1 R n m M x B hM hx hB.
  apply: ge_ereal_sup=> q [->|[u [v [hu [hv [huN [hvN ->]]]]]]].
  + exact: mk2_height_curvature_nonnegative.
  + have hProj := height_projector_fixed hM hx hv.
    have hDv := hDval v; rewrite hProj in hDv.
    rewrite hEq //.
    exact: (@mk2_height_curvature_unit_bound R n m M x v u d (D v) hx hv hvN huN hd hDv).
Qed.
End HeightCurvatureSecondForm.
