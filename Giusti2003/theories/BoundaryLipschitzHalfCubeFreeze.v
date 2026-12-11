(** Giusti (2003), section 10.3, the regular-boundary argument.
    A Lipschitz bound on a round chart patch supplies the
    freezing modulus in (10.42)–(10.45) on its inscribed
    half-cubes. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm InnerNormInequalities RealNormUP HilbertFormCompactness
  Hom SymmetricForms SymmetricOperatorNorm RealPower.
From Giusti2003 Require Import BoundaryHalfCube.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryLipschitzHalfCubeFreeze.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z)).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation B d := [set x : E | NX x < d].
Variable A : X -> S_m H R^o 2.
Variables (d L : R).
Hypotheses (hd : 0 < d) (hL : 0 <= L)
  (hLip : forall x y, B d x -> B d y -> (op (A y-A x)%R <= (L*NX (y-x))%:E)%E).
Local Notation K := (Num.sqrt (m%:R) : R).
Local Notation C := (L*K).
Local Notation omega s := (C*s).

Theorem giusti_10_13_lipschitz_half_cube_freeze :
  exists d0 : R, 0 < d0 /\ d0 <= 1 /\
    (forall s, 0 < s -> s <= d0 -> Q s `<=` B d) /\
    0 <= C /\
    (forall s, 0 < s -> 0 <= omega s <= C*real_power s 1) /\
    (forall s, 0 < s -> s <= d0 -> forall x, Q s x -> (op (A 0-A x)%R <= (omega s)%:E)%E) /\
    forall eps, 0 < eps -> exists r, 0 < r /\ forall s, 0 < s -> s < r -> (omega s)^+2 <= eps.
Proof.
have hK := sqrtr_ge0 (m%:R : R).
have hC : 0 <= C := mulr_ge0 hL hK.
have hD : 0 < 2*(1+K) by lra.
pose a := d/(2*(1+K)).
pose d0 := Order.min a 1.
have ha : 0 < a by rewrite /a divr_gt0.
have hd0 : 0 < d0 by rewrite /d0 lt_min ha ltr01.
have hd1 : d0 <= 1 by rewrite /d0 ge_min lexx orbT.
have hda : d0 <= a by rewrite /d0 ge_min lexx.
have hSub s (hs : 0 < s) (hS : s <= d0) : Q s `<=` B d.
  move=> x hx.
  have h := @giusti_10_7_half_cube_radius R n s hs x hx.
  have hKa : K*s <= K*a := @ler_wpM2l R _ hK _ _ (le_trans hS hda).
  have hAd : K*a < d.
    have e0 : K*a = d*(K/(2*(1+K))) by rewrite /a mulrCA.
    rewrite e0 -{2}[d]mulr1 (ltr_pM2l hd) ltr_pdivrMr // mul1r.
    have e : 2*(1+K) = K+(2+K) by ring.
    rewrite e ltrDl.
    lra.
  exact: le_lt_trans (le_trans h hKa) hAd.
exists d0; split=> //; split=> //; split=> //; split=> //; split.
- move=> s hs.
  rewrite (@real_power_one_exponent R s (ltW hs)).
  by apply/andP; split; [exact: mulr_ge0 hC (ltW hs) | exact: lexx _].
split.
- move=> s hs hS x hx.
  have h0 : B d 0 by change (NX (0:X)<d); rewrite inner_norm0.
  have hE := @hLip x 0 (hSub s hs hS x hx) h0.
  rewrite sub0r inner_normN in hE.
  apply: le_trans hE (lee_tofin _).
  rewrite -mulrA.
  exact: (@ler_wpM2l R _ hL _ _ (@giusti_10_7_half_cube_radius R n s hs x hx)).
move=> eps he.
have hSq : 0 < Num.sqrt eps by rewrite sqrtr_gt0.
have hPlus : 0 < C+1 by lra.
pose r := Num.sqrt eps/(C+1).
have hr : 0 < r by rewrite /r divr_gt0.
exists r; split=> // s hs hSR.
have e0 : ((C+1)*s <= Num.sqrt eps) -> C*s <= Num.sqrt eps.
  move=> h0; have h1 : C*s <= (C+1)*s by rewrite (ler_pM2r hs) lerDl.
  exact: le_trans h1 h0.
have h1 : (C+1)*s <= Num.sqrt eps.
  apply: ltW.
  move: hSR.
  by rewrite /r ltr_pdivlMr // [s*(C+1)]mulrC.
rewrite -[eps](sqr_sqrtr (ltW he)).
rewrite (ler_sqr (mulr_ge0 hC (ltW hs)) (sqrtr_ge0 _)).
exact: e0 h1.
Qed.
End BoundaryLipschitzHalfCubeFreeze.
