(** Menne (2013), Lemma 3.21, p. 742. The cut-off construction is
    P + phi (Psi-P). All its derivatives agree with those of Psi
    near the closed inner ball and with those of P near the closed
    exterior. The two open plateaux also handle their boundary points. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra ring.
From Federer Require Import Hom TensorUP InnerProductUP InnerNorm HilbertFormCompactness
  RealNormUP NormDifferentialUP NormOpenDomainLaws NormRegularity NormRegularityOperations
  NormRegularityBilinear ContinuousMultilinearSealed NormHigherDifferentialUP
  NormHigherDifferentialLocal.
From Menne2013 Require Import TaylorCutoffProfile.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section Construction.
Variable R : realType.
Variable H : lmodType R.
Variable B : H -> H -> R.
Hypothesis hB : is_inner_product B.
Local Notation N := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation Z := (fun i => @ContinuousMultilinear.space R i H R^o N NS hN hNS).
Local Notation ev := (fun i => @ContinuousMultilinear.evaluation R i H R^o N NS hN hNS).
Local Notation ZN := (fun i => @ContinuousMultilinear.norm R i H R^o N NS hN hNS).
Local Notation hZ := (fun i => @ContinuousMultilinear.laws R i H R^o N NS hN hNS).
Variables P Psi : H -> R.
Variable a : H.
Variable delta : R.

(** Source for [menne_taylor_replacement]: Menne (2013), Lemma 3.21,
    the displayed construction with its scalar radial factor. *)
Definition menne_taylor_replacement (x : H) : R :=
  P x + menne_taylor_cutoff B a delta x * (Psi x - P x).

(** Source for [menne_taylor_replacement_smooth]: the class assertion
    in the construction of Menne (2013), Lemma 3.21, for smooth data. *)
Lemma menne_taylor_replacement_smooth :
  norm_class_all_orders hN hNS (fun _ => True) P ->
  norm_class_all_orders hN hNS (fun _ => True) Psi ->
  norm_class_all_orders hN hNS (fun _ => True) menne_taylor_replacement.
Proof.
move=> hP hPsi k.
have hDiff := @norm_class_subtract R H R^o N NS hN hNS (fun _ => True)
  Psi P k (hPsi k) (hP k).
have hCutoff := @menne_taylor_cutoff_smooth R H B hB a delta k.
have hProduct := @norm_class_scalar_product R H R^o N NS hN hNS
  (fun _=>True) (menne_taylor_cutoff B a delta) (fun x => Psi x - P x) k
  hCutoff hDiff.
exact: (norm_class_add (hP k) hProduct).
Qed.

(** Source for [menne_taylor_replacement_inner]: Menne (2013), Lemma 3.21.
    The original derivatives are preserved throughout the inner closed ball. *)
Lemma menne_taylor_replacement_inner (hd : 0 < delta) k x (A : Z k) :
  N (x-a) <= delta / 2 ->
  (has_norm_higher_differential N ev ZN (fun _ => True) menne_taylor_replacement k x A <->
   has_norm_higher_differential N ev ZN (fun _ => True) Psi k x A).
Proof.
move=> hx.
pose O y := N (y-a) < 5 * delta / 8.
have hO : O x.
  apply: le_lt_trans hx _.
  change (is_true (delta / 2 < 5 * delta / 8)).
  rewrite (ltr_pdivlMr _ _ (ltr0n R 8)).
  have he : delta / 2 * 8 = 4 * delta by field.
  rewrite he; nra.
apply: (@norm_higher_differential_local_agreement R H R^o N NS hN hNS
  Z ev ZN hZ k (fun _ => True) (fun _ => True) O menne_taylor_replacement Psi).
- move=> y hy; exact: (norm_open_ball_domain_interior hN hy).
- by move=> y _.
- move=> y hy _; rewrite /menne_taylor_replacement (@menne_taylor_cutoff_inner R H B hB a delta y hd hy).
  by rewrite mul1r addrC subrK.
exact: hO.
Qed.

(** Source for [menne_taylor_replacement_outer]: Menne (2013), Lemma 3.21.
    The exterior agrees with P on the open plateau about the exterior. *)
Lemma menne_taylor_replacement_outer (hd : 0 < delta) k x (A : Z k) :
  delta <= N (x-a) ->
  (has_norm_higher_differential N ev ZN (fun _ => True) menne_taylor_replacement k x A <->
   has_norm_higher_differential N ev ZN (fun _ => True) P k x A).
Proof.
move=> hx.
pose O y := 7 * delta / 8 < N (y-a).
have hO : O x.
  apply: lt_le_trans _ hx.
  change (is_true (7 * delta / 8 < delta)).
  rewrite (ltr_pdivrMr _ _ (ltr0n R 8)); nra.
apply: (@norm_higher_differential_local_agreement R H R^o N NS hN hNS
  Z ev ZN hZ k (fun _ => True) (fun _ => True) O menne_taylor_replacement P).
- move=> y hy.
  exists (N (y-a) - 7 * delta / 8); split; first by rewrite subr_gt0.
  move=> v hv; rewrite /O.
  have h := real_seminorm_triangle hN.1 (y+v-a) (-v).
  have h0 : y+v-a+(-v) = y-a by rewrite (addrAC y v (-a)) addrK.
  rewrite h0 (real_seminorm_negate hN.1) in h.
  lra.
- by move=> y _.
- move=> y hy _; rewrite /menne_taylor_replacement (@menne_taylor_cutoff_outer R H B hB a delta y hd hy).
  by rewrite mul0r addr0.
exact: hO.
Qed.
End Construction.
