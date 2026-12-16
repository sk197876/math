(** Menne (2013), Lemma 3.6, p. 725. Differentiate the evaluation
    of the first differential and control it by the second derivative.
    These are the scalar functions integrated along the segment between
    the two weak gradients in the difference equation. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals.
From Federer Require Import Hom RealNormUP NormClassOneUP NormDifferentialUP
  NormDifferentialFiniteCalculus NormDifferentialConvexBound
  ContinuousMultilinearUP ContinuousMultilinearNorm ContinuousMultilinearSealed
  ContinuousMultilinearOne ContinuousMultilinearEvaluationBound
  MultilinearArguments MultilinearSuccessorArguments NormHigherDifferentialUP NormHigherDifferentialFields.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HessianSlot.
Variables (R : realType) (H : lmodType R).
Variable N : H -> R.
Hypothesis hN : is_real_norm N.
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o N NS hN hNS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o N NS hN hNS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o N NS hN hNS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o N NS hN hNS).
Local Notation DN f j x z := (has_norm_higher_differential N ev ZN setT f j x z).
Variables (G : H -> R^o) (D : forall j, H -> Z j).
Hypothesis hD : forall j x, DN G j x (D j x).
Local Notation DG z := (continuous_multilinear_one_operator (hZ 1%N) (D 1%N z)).
Local Notation slot w v := (multilinear_successor_arguments [ffun _ : 'I_1 => w] v).

Theorem menne_3_6_hessian_slot_differential w x :
  exists L : Hom H R^o,
    has_norm_differential N NS setT (fun q => DG q w) x L /\
    forall v, L v = ev 2%N (slot w v) (D 2%N x).
Proof.
have [L [hL hEq]] := @norm_higher_differential_field_step_elim
  R H R^o N hN Z ev ZN setT G 1%N (D 1%N)
  x (D 2%N x) (fun q _ => hD 1%N q) (hD 2%N x).
pose args := [ffun _ : 'I_1 => w].
pose B := ev 1%N args.
have hb := continuous_multilinear_evaluation_bounded hN (hZ 1%N) args.
have hd := norm_differential_postcompose hN hL hb.
exists (hom_comp B L); split; first exact hd.
by move=> v; rewrite hom_compE /B hEq.
Qed.

Corollary menne_3_6_hessian_slot_lipschitz (M : R) :
  0 <= M -> (forall x, ZN 2%N (D 2%N x) <= M) ->
  forall w x y, `|DG x w-DG y w| <= M*N w*N (x-y).
Proof.
move=> hM hBound w x y.
have hW : 0 <= N w := real_seminorm_nonnegative hN.1 w.
apply: (@norm_differential_convex_bound R H R^o N NS hN hNS setT setT
  (fun q => DG q w) (M*N w) (fun _ _ _ _ _ _ _ => I) (mulr_ge0 hM hW) _ x y I I).
move=> q _.
have [L [hL hSlot]] := menne_3_6_hessian_slot_differential w q.
exists L; split; first exact hL.
move=> v; rewrite hSlot.
have h := multilinear_operator_bound
  (continuous_multilinear_norm_laws (hZ 2%N) (D 2%N q)) (slot w v).
have e : (\prod_(i < 2) N ((slot w v) i)) = N w * N v.
  rewrite /multilinear_successor_arguments multilinear_arguments_cast_product.
  by rewrite multilinear_arguments_product !big_ord1 !ffunE.
rewrite e in h.
have hV : 0 <= N v := real_seminorm_nonnegative hN.1 v.
apply: le_trans h _.
rewrite -mulrA.
exact: (@ler_wpM2r R _ (mulr_ge0 hW hV) _ _ (hBound q)).
Qed.
End HessianSlot.
