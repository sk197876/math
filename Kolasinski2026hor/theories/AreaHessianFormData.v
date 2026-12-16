(** MK2, Lemma 7.6. Represent the Hessian of the modified
    area integrand by the actual symmetric forms used by the
    energy comparison and by Menne's interior estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP
  NormHigherDifferentialUP NormHigherDifferentialUnique ContinuousMultilinearUP
  ContinuousMultilinearSealed ContinuousMultilinearOne SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms EllipticInnerTwoForm WhitneyPolynomialDifferenceBound.
From Menne2013 Require Import HessianSymmetricForms.
From MK2 Require Import AreaIntegrand AreaIntegrandOrigin Ellipticity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AreaHessianFormData.
Variable R : realType.
Variables m n : nat.
Local Notation H := (Hom (R_n R m.+1) (R_n R n)).
Local Notation Phi := (@mk2_7_2_area_integrand R m.+1 n).
Local Notation B := (@euclidean_hom_inner_product R m.+1 n).
Local Notation hB := (@euclidean_hom_inner_productP R m.+1 n).
Local Notation N := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o N NS hN hNS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o N NS hN hNS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o N NS hN hNS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o N NS hN hNS).
Local Notation DN f j x z := (has_norm_higher_differential N ev ZN setT f j x z).

Local Notation DG E x := (continuous_multilinear_one_operator (hZ 1%N) (E 1%N x)).

Local Notation Form := (S_m H R^o 2).
Local Notation op := (@symmetric_operator_norm R H R^o N hN.1 NS 2).
Local Notation A0 := (@mk2_6_5_laplacian_form R m.+1 n).
Local Notation dot := (@euclidean_hom_inner_product R m.+1 n).
Local Notation two v w := ([ffun i : 'I_2 => if i == ord0 then v else w]).

Theorem mk2_7_6_actual_area_hessian_forms_with_slots (G : H -> R) (D E : forall j, H -> Z j) eta epsilon :
  0 <= eta ->
  (forall j x, DN Phi j x (D j x) /\ DN G j x (E j x)) ->
  (forall j x, N x <= eta -> D j x=E j x) ->
  (forall x u, (1-epsilon)*(N u)^+2 <= ev 2%N [ffun _ : 'I_2 => u] (E 2%N x)
     <= (1+epsilon)*(N u)^+2) ->
  (forall x, ZN 2%N (E 2%N x-D 2%N 0) <= epsilon) ->
  exists Hess : H -> Form,
    (forall x t, Hess x t=ev 2%N [ffun j => tnth t j] (E 2%N x)) /\
    (forall x, op (Hess x)=(ZN 2%N (E 2%N x))%:E) /\
    Hess 0 = A0 /\
    (forall x, (op (Hess x-A0)%R <= epsilon%:E)%E) /\
    (forall x, (op (Hess x) <= (1+epsilon)%:E)%E) /\
    (forall x u, (1-epsilon)*(N u)^+2 <= elliptic_form_value (Hess x) u u) /\
    (forall x y, op (Hess x-Hess y)%R=(ZN 2%N (E 2%N x-E 2%N y))%:E) /\
    forall w, exists L : H -> Hom H R^o,
      (forall z, has_norm_differential N NS setT (fun q => DG E q w) z (L z)) /\
      forall z v, L z v=elliptic_form_value (Hess z) v w.
Proof.
move=> hEta hDE hSame hEll hNear.
have [Hess [hH [hN0 [hDiff hS]]]] :=
  @menne_3_6_actual_hessian_forms R H N hN G E (fun j x => (hDE j x).2).
have hEval x v w : elliptic_form_value (Hess x) v w = ev 2%N (two v w) (E 2%N x).
  rewrite /elliptic_form_value hH.
  have e : [ffun j => tnth [tuple v;w] j] = two v w.
    apply/ffunP=> j; case: (area_hessian_slot_cases j)=> ->;
    by rewrite !ffunE.
  by rewrite e.
have [_ [_ [A [hA hRef]]]] := @mk2_7_3_area_origin_differentials R m n.
have eD := norm_higher_differential_unique hN hNS hZ (hDE 2%N 0).1 hA.
have eE : D 2%N 0=E 2%N 0 := hSame 2%N 0 ltac:(by rewrite inner_norm0).
have e0 : Hess 0=A0.
  apply: sform_ext=> /tupleP [x t]; case/tupleP: t=> y t; rewrite (tuple0 t).
  change (elliptic_form_value (Hess 0) x y=elliptic_form_value A0 x y).
  by rewrite hEval -eE eD hRef mk2_6_5_laplacian_form_value.
have hClose x : (op (Hess x-A0)%R <= epsilon%:E)%E by rewrite -e0 hDiff -eE lee_fin.
have hA0 : (op A0 <= 1%:E)%E.
  exact: (proj2_sig (cid (@elliptic_inner_two_form_exists R H dot hB))).2.
have hBound x : (op (Hess x) <= (1+epsilon)%:E)%E.
  have h := @symmetric_operator_norm_add_bound R H R^o N hN.1 NS hNS.1 2
    (Hess x-A0) A0 epsilon 1 (hClose x) hA0.
  by rewrite subrK addrC in h.
have hLower x v : (1-epsilon)*(N v)^+2 <= elliptic_form_value (Hess x) v v.
  have e : two v v = [ffun _ : 'I_2 => v] by apply/ffunP=> i; rewrite !ffunE if_same.
  by rewrite hEval e; exact: (andP (hEll x v)).1.
exists Hess; split; first exact hH.
split; first exact hN0.
split; first exact e0.
split; first exact hClose.
split; first exact hBound.
split; first exact hLower.
split; first exact hDiff.
move=> w; have [L [hL hEq]] := hS w.
exists L; split; first exact hL.
move=> z v; rewrite hEq.
exact: (elliptic_form_symmetric_bilinear (Hess z)).2.
Qed.

Theorem mk2_7_6_actual_area_hessian_forms (G : H -> R) (D E : forall j, H -> Z j) eta epsilon :
  0 <= eta ->
  (forall j x, DN Phi j x (D j x) /\ DN G j x (E j x)) ->
  (forall j x, N x <= eta -> D j x=E j x) ->
  (forall x u, (1-epsilon)*(N u)^+2 <= ev 2%N [ffun _ : 'I_2 => u] (E 2%N x)
     <= (1+epsilon)*(N u)^+2) ->
  (forall x, ZN 2%N (E 2%N x-D 2%N 0) <= epsilon) ->
  exists Hess : H -> Form,
    Hess 0 = A0 /\
    (forall x, (op (Hess x-A0)%R <= epsilon%:E)%E) /\
    (forall x, (op (Hess x) <= (1+epsilon)%:E)%E) /\
    (forall x u, (1-epsilon)*(N u)^+2 <= elliptic_form_value (Hess x) u u) /\
    (forall x y, op (Hess x-Hess y)%R=(ZN 2%N (E 2%N x-E 2%N y))%:E) /\
    forall w, exists L : H -> Hom H R^o,
      (forall z, has_norm_differential N NS setT (fun q => DG E q w) z (L z)) /\
      forall z v, L z v=elliptic_form_value (Hess z) v w.
Proof.
move=> hEta hDE hSame hEll hNear.
have [Hess [_ [_ h]]] := @mk2_7_6_actual_area_hessian_forms_with_slots G D E eta epsilon
  hEta hDE hSame hEll hNear.
by exists Hess.
Qed.
End AreaHessianFormData.
