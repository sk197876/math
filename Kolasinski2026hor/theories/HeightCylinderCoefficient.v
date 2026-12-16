(** MK2, Remark 4.9. Bound the coefficient in Corollary 4.8
    and let the excess in the cutoff slope tend to zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP NormMetric HilbertFormCompactness
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP MeasureUP MeasureBasic
  MeasureIntegralUP SummableRealFunctionUP SmoothCompactSet
  ExtendedPositivePower RealPower RealPowerHalfNatural.
From MK2 Require Import HeightCurvatureBound HeightTube.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightCylinderCoefficient.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation X := (R_n R n).
Local Notation K := (@mk2_height_curvature_bound R n m).
Local Notation rad := (@mk2_height_curvature_radius R n m).
Local Notation root a := (extended_positive_power a (1/2)).

Lemma mk2_height_cylindrical_coefficient (M : set E) (r A : R) :
  @mk2_4_1_height_setup R n m M -> 0<r -> ((4*r)%:E<=rad M)%E -> r^-1<=A ->
  2*(2*A+n%:R*fine (K M))<=(4+n%:R)*A.
Proof.
move=> hM hr hRad hA.
pose k := fine (K M).
have hK0 := @mk2_height_curvature_nonnegative R n m M.
have hk0 : 0<=k := fine_ge0 hK0.
have hRi : 0<r^-1 by rewrite invr_gt0.
have hk : 2*k<=r^-1.
  case: (eqVneq k 0)=> [->|hNZ]; first by rewrite mulr0 ltW.
  have hkP : 0<k by rewrite lt_neqAle hk0 andbT eq_sym.
  have hKfin : K M \is a fin_num by rewrite (ge0_fin_numE hK0); exact: hM.2.
  have hKE : K M = k%:E := esym (fineK hKfin).
  have hN0 : K M <> 0%E.
    rewrite hKE=> hEq.
    have hkz : k = 0 := EFin_inj hEq.
    by move: hNZ; rewrite hkz eqxx.
  have h4 : 4*r<=k^-1.
    move: hRad; rewrite /mk2_height_curvature_radius; case: pselect=> [hEq|_]; first by exfalso; exact: hN0 hEq.
    by rewrite lee_fin.
  have hB := ler_wpM2r hk0 h4.
  rewrite (mulVf hNZ) in hB.
  rewrite -div1r ler_pdivlMr //.
  have hC : (2*k)*r<=(4*r)*k.
    have hPos := mulr_ge0 (ltW hr) hk0.
    nra.
  exact: le_trans hC hB.
have hN := ler_wpM2l (ler0n R n) (le_trans hk hA).
rewrite -/k; nra.
Qed.

Lemma mk2_height_root_fin (s : R) : 0<=s -> root (s%:E) = (Num.sqrt s)%:E.
Proof.
move=> hs; rewrite /extended_positive_power.
congr (EFin _).
case: (eqVneq s 0)=> [->|hNZ].
- by rewrite real_power_zero_base ?divf_neq0 ?oner_neq0 ?pnatr_eq0 // sqrtr0.
- apply: real_power_positive_square_root.
  by rewrite lt_neqAle eq_sym hNZ hs.
Qed.

Lemma mk2_height_cylinder_take_limit (t Ht : \bar R) (c r : R) :
  0<c -> 0<r ->
  (forall e, 0<e -> (t<= (c*(r^-1+e))%:E*Ht)%E) ->
  (0<=Ht)%E -> (t<=(c/r)%:E*Ht)%E.
Proof.
move=> hc hr hB hH.
case: Ht hB hH=> [a hB ha|hB _|hB hH].
- move: ha; rewrite lee_fin=> ha.
  apply: contraT; rewrite -ltNge -EFinM=> hLt.
  have hFin : (t < +oo)%E.
    apply: le_lt_trans (hB 1 ltr01) _.
    by rewrite -EFinM ltry.
  have hLo : (-oo < t)%E := lt_le_trans (ltNyr _) (ltW hLt).
  have hTF : t \is a fin_num by rewrite fin_numElt hLo hFin.
  have ht := fineK hTF.
  have hPos : c/r*a<fine t by move: hLt; rewrite -ht lte_fin.
  have he : exists e : R, 0<e /\ c*e*a<fine t-c/r*a.
    case: (eqVneq a 0) hPos ha=> [->|hNZ] hPos ha.
    + exists 1; split; first exact: ltr01.
      by move: hPos; rewrite !mulr0 subr0.
    + have hA : 0<a by rewrite lt_neqAle ha andbT eq_sym.
      pose d := fine t-c/r*a.
      have hd : 0<d by rewrite /d subr_gt0.
      pose e := d/(2*(c*a)).
      have he : 0<e by rewrite /e divr_gt0 ?mulr_gt0 ?ltr0n.
      exists e; split=> //.
      have hEq : c*e*a=d/2.
        by rewrite /e; field; rewrite ?gt_eqF.
      rewrite hEq /d ltr_pdivrMr ?ltr0n //; lra.
  have [e [heP hEx]] := he.
  have hU := hB e heP.
  rewrite -ht -EFinM lee_fin in hU.
  nra.
- have hR : 0<c/r by rewrite divr_gt0.
  by rewrite (gt0_muley (lte_tofin hR)) leey.
- by move: hH; rewrite leeNy_eq.
Qed.

End HeightCylinderCoefficient.
