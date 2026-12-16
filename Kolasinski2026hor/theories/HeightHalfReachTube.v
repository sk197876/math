(** MK2, Remark 4.9. Under the half-reach condition the cylinder
    is in the projection domain, and the curvature times the height
    is at most one half. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness.
From Federer1959 Require Import ReachDefinition DistanceLipschitz.
From MK2 Require Import HeightTube HeightCurvatureBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightHalfReachTube.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation E := (inner_metric_space hP).
Local Notation reach := (@federer1959_reach R n).
Local Notation D := (@federer1959_distance R n).
Local Notation K := (@mk2_height_curvature_bound R n m).
Local Notation U := (@mk2_height_tube R n m).
Local Notation rad := (@mk2_height_curvature_radius R n m).

Lemma mk2_height_half_reach_controls (M : set E) (x : E) :
  closed M -> M !=set0 -> @mk2_4_1_height_setup R n m M ->
  (0<reach M)%E -> (reach M<=rad M)%E -> (D M x<=(1/2:R)%:E*reach M)%E ->
  U M x /\ (K M*D M x<=(1/2:R)%:E)%E.
Proof.
move=> hc hNE hM hR hRK hDX.
pose d := fine (D M x).
have hD : D M x = d%:E := esym (fineK (federer1959_4_8_1_distance_finite hc hNE x)).
have hR2 : (D M x<reach M)%E.
  case hReach: (reach M)=> [s| |].
  - apply: le_lt_trans hDX _.
    have hs : 0<s by move: hR; rewrite hReach lte_fin.
    rewrite hReach -EFinM lte_fin; lra.
  - by rewrite hD ltry.
  - by move: hR; rewrite hReach ltNge leNy0.
split.
- rewrite /mk2_height_tube /= lt_min; apply/andP; split=> //.
  exact: lt_le_trans hR2 hRK.
- case: (pselect (K M = 0%E))=> [->|hK].
    by rewrite mul0e lee_fin divr_ge0 ?ler0n.
  have hK0 := @mk2_height_curvature_nonnegative R n m M.
  have hKF : K M \is a fin_num by rewrite (ge0_fin_numE hK0); exact: hM.2.
  pose k := fine (K M).
  have hKE : K M = k%:E := esym (fineK hKF).
  have hk : 0<k.
    have hk0 := fine_ge0 hK0.
    rewrite lt_neqAle hk0 andbT eq_sym.
    apply/eqP=> he; apply: hK; by rewrite hKE he.
  have hRK' : (reach M<=(k^-1)%:E)%E.
    by move: hRK; rewrite /mk2_height_curvature_radius; case: pselect.
  have hX : (D M x<=(1/2:R)%:E * (k^-1)%:E)%E.
    apply: le_trans hDX _.
    apply: lee_wpmul2l; first by rewrite lee_fin divr_ge0 ?ler0n.
    exact: hRK'.
  have hx : d<=1/2*k^-1 by move: hX; rewrite hD -EFinM lee_fin.
  rewrite hKE hD -EFinM lee_fin.
  apply: le_trans (ler_wpM2l (ltW hk) hx) _.
  by rewrite mulrCA mulfV ?gt_eqF // mulr1.
Qed.
End HeightHalfReachTube.
