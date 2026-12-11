(** Federer (1969), 5.2.7, p. 542: coordinate estimates control the
    norm of a convolution differential on the finite-dimensional source. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness FiniteCoordinates RealNormUP NormFiniteLinearBound NormOperatorNormUP NormClassOneUP
  ContinuousOperatorUP ContinuousOperatorSealed ContinuousOperatorFiniteCoordinates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [kernel_differential_coordinate_bound]: Federer
    5.2.7, p. 542, the partial-derivative identities. To transfer
    these estimates to an actual differential, the estimates in
    finitely many basis directions give a common operator-norm bound
    by the finite-coordinate theorem of 3.1.1, p. 211. *)
Theorem kernel_differential_coordinate_bound (R:realType) m (Y:lmodType R)
    (NY:Y->R) (hNY:is_real_norm NY) :
  exists C:R, 0<C /\ forall (L:Hom (R_n R m) Y) d, 0<=d ->
    (forall i:'I_m, NY (L (@coordinate_basis R m i))<=d) ->
    forall v, NY (L v)<=C*d*inner_norm (@euclidean_inner_productP R m) v.
Proof.
pose X := R_n R m.
pose N := inner_norm (@euclidean_inner_productP R m).
pose hN := inner_norm_real_norm (@euclidean_inner_productP R m).
pose Z := @ContinuousOperator.space R X Y N NY hN hNY.
pose ev := @ContinuousOperator.evaluation R X Y N NY hN hNY.
pose ZN := @ContinuousOperator.norm R X Y N NY hN hNY.
pose hZ := @ContinuousOperator.laws R X Y N NY hN hNY.
have [C [hC hMaximum]] := @continuous_operator_finite_coordinate_bound R X Y Z N NY hN hNY
  ev ZN hZ m (@coordinate_basis R m) (@coordinate_basisP R m).
exists C; split; first exact hC.
move=>L d hd hCoords v.
have hL := @norm_finite_linear_bounded R X Y N NY hN hNY m
  (@coordinate_basis R m) (@coordinate_basisP R m) L.
have [z hz] := @continuous_operator_surjective R X Y N NY Z ev ZN hZ L hL.
have hEval i : NY (ev z (@coordinate_basis R m i))<=d.
  by rewrite hz; exact: hCoords.
have hSize := hMaximum z d hd hEval.
have hTerm := @norm_operator_bound R X Y N NY (ev z) (ZN z)
  (@continuous_operator_norm_laws R X Y N NY Z ev ZN hZ z) v.
rewrite hz in hTerm.
exact: le_trans hTerm (ler_wpM2r (real_seminorm_nonnegative hN.1 v) hSize).
Qed.

(** Source for [kernel_differential_coordinate_continuous]: Federer
    5.2.7, p. 542, class one of the convolution follows once each
    coordinate derivative is a continuous convolution. The finite
    coordinate bound is uniform in the vector argument. *)
Theorem kernel_differential_coordinate_continuous (R:realType) m (Y:lmodType R)
    (NY:Y->R) (hNY:is_real_norm NY) (A:R_n R m->Prop) (D:R_n R m->Hom (R_n R m) Y) :
  (forall i:'I_m, norm_class_zero (inner_norm (@euclidean_inner_productP R m)) NY A
    (fun x=>D x (@coordinate_basis R m i))) ->
  norm_field_continuous (inner_norm (@euclidean_inner_productP R m)) NY A D.
Proof.
move=>hCoord x hx e he.
pose X := R_n R m.
pose N := inner_norm (@euclidean_inner_productP R m).
have [C [hC hBound]] := @kernel_differential_coordinate_bound R m Y NY hNY.
pose b := e/C.
have hb : 0<b by rewrite /b divr_gt0.
have hAt i : exists r:R, 0<r /\ forall h:X, A (x+h) -> N h<r ->
  NY (D (x+h) (@coordinate_basis R m i)-D x (@coordinate_basis R m i))<b.
  exact: (hCoord i x hx).2 _ hb.
have [rho hRho] := choice hAt.
pose d := \big[Order.min/1]_(i:'I_m) rho i.
have hd : 0<d.
  rewrite /d; apply: (big_ind (fun z:R=>0<z)); first exact: ltr01.
  - by move=>u v hu hv; rewrite lt_min hu hv.
  - move=>i _; exact: (hRho i).1.
exists d; split=>// h hh hSmall v.
have hS i : d<=rho i := bigmin_le 1 i rho.
have hCoords i : NY ((D (x+h)-D x) (@coordinate_basis R m i))<=b.
  change (is_true (NY (D (x+h) (@coordinate_basis R m i)-D x (@coordinate_basis R m i))<=b)).
  exact: ltW ((hRho i).2 _ hh (lt_le_trans hSmall (hS i))).
have hFinal := hBound (D (x+h)-D x) b (ltW hb) hCoords v.
have hEq : C*b=e by rewrite /b mulrC divfK ?gt_eqF.
by rewrite hEq in hFinal.
Qed.
