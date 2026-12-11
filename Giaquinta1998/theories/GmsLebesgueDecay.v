(** Giaquinta, Modica and Souček (1998), vol. II, Chap. 2, Sec. 4.3,
    proof of Lemma 1, p. 232: a Sobolev function with [p > n - 1] has a
    Lebesgue value at every point where the energy [int_{U(x,s)} |Df|^p]
    is [O(s)] as [s -> 0]. Blueprint lemma [lem:decay] of
    [blueprint/gms_blueprint.tex]. The mean oscillation estimate is the
    Poincaré inequality of Gilbarg and Trudinger (2001), (7.45), p. 164,
    with Hölder's inequality, (7.7), p. 146, following the method of Evans
    and Gariepy (1992), §4.8, Theorem 1, pp. 160–162. *)
From mathcomp Require Import all_boot all_order all_algebra archimedean
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNormedTopology RealNormUP NormMetric
  EuclideanLebesgueDimensions EuclideanBallVolume RealPower RealPowerSuccessor
  RealPowerNaturalHausdorff RealPowerDivision
  ConjugateExponents MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP TotalLoneSummability TotalScalarLpUP
  TotalScalarLpClosure TotalScalarLpFiniteSeminorm.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevLonePassage PotentialMorreyMollification
  PotentialMeanPoincareWeakInterior.
From Giaquinta1998 Require Import GmsLebesguePoint GmsBallNorms GmsDyadic.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [gms_holder_exponent_identity]: the exponent identity
    [M^(1 - 1/p) Q^(1/p) = (Q/M)^(1/p) M] used after Hölder's inequality
    in the proof of blueprint lemma [lem:decay]. *)
Lemma gms_holder_exponent_identity (R : realType) (M Q p : R) :
  0 < M -> 0 <= Q -> 1 < p ->
  real_power M (finite_conjugate_exponent p)^-1 * real_power Q p^-1 =
  real_power (Q / M) p^-1 * M.
Proof.
move=> hM hQ hp.
have hq : (finite_conjugate_exponent p)^-1 = 1 - p^-1.
  by have := finite_conjugate_exponent_reciprocals hp; lra.
have eQ : Q = Q / M * M by rewrite divfK // gt_eqF.
have hQM : 0 <= Q / M by rewrite divr_ge0 // ltW.
have hM0 : 0 <= M := ltW hM.
rewrite [in real_power Q _]eQ real_power_product // hq.
rewrite mulrCA -real_power_add_exponents_positive // subrK.
by rewrite real_power_one_exponent // ltW.
Qed.

(** Source for [gms_holder_exponent]: the Hölder exponent
    [1 - (n - 1)/p] of Giaquinta, Modica and Souček (1998), vol. II,
    p. 232, Lemma 1(ii); blueprint theorem [thm:main]. *)
Definition gms_holder_exponent (R : realType) (n : nat) (p : R) : R :=
  1 - n.-1%:R / p.

(** Source for [gms_decay_constant]: the constant of the estimate
    [eq:decay:estimate] of blueprint lemma [lem:decay]; it depends only on
    [n], [p] and the energy density bound [t]. *)
Definition gms_decay_constant (R : realType) (n : nat) (p t : R) : R :=
  2 ^+ n * (1 + (2^-1 * real_power (2 ^+ n.-1) p^-1 + 2 ^+ n) /
    (1 - 2^-1 * real_power (2 ^+ n.-1) p^-1)) *
  (2 ^+ n * real_power (t / euclidean_unit_ball_volume R n) p^-1) *
  real_power 2 (gms_holder_exponent n p).

Section Decay.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Variables (c : T) (p r0 s0 t : R).
Local Notation B a := [set x : T | NX (x - c) < a].
Local Notation mu a := (measure_restrict Leb (B a)).
Local Notation hM a := (measure_restrict_is_measure hLeb (B a)).
Local Notation L a q g := (total_scalar_lp (mu a) q%:E g).
Local Notation N a q g := (finite_total_scalar_lp_norm (mu a) q%:E g).
Local Notation mass a := (omega * a ^+ n).
Variables (f : X -> R) (w : 'I_n -> X -> R).
Local Notation W x := ([ffun j => w j x] : X).
Local Notation Wlen := (fun x => NX (W x)).
Hypotheses (hn : (0 < n)%N) (hp : 1 < p) (hpn : (n.-1)%:R < p).
Hypotheses (hs0 : 0 < s0) (hs0r : s0 < r0) (ht : 0 <= t).
Hypothesis hf : L r0 p f.
Hypothesis hw : forall j, L r0 p (w j) /\
  @has_weak_derivative R n (B r0) (@gt_ball_norm_domain_interior R n c r0)
    1%N (gt_one_coordinate_multiindex j) f (w j).
Hypothesis hW : forall s, 0 < s -> s <= s0 ->
  L s p Wlen /\ N s p Wlen <= real_power (t * s) p^-1.

Let Phi s := 2 ^+ n * s * real_power (t * s / mass s) p^-1.
Let theta : R := 2^-1 * real_power (2 ^+ n.-1) p^-1.

Let homega : 0 < omega.
Proof. by have [_ ?] := euclidean_unit_ball_volumeE R n. Qed.

Let hmass s : 0 < s -> 0 < mass s.
Proof. by move=> hs; rewrite mulr_gt0 // exprn_gt0. Qed.

Let hmassE s : 0 < s -> mu s setT = (mass s)%:E.
Proof.
move=> hs; rewrite /measure_restrict setIT.
have e : B s = [set y : T | `|y - c| < s].
  by apply/seteqP; split=> z /=; rewrite inner_norm_topologyE.
by rewrite e; exact: euclidean_ball_measure.
Qed.

Let hPhi0 s : 0 < s -> 0 <= Phi s.
Proof.
move=> hs; rewrite /Phi mulr_ge0 ?real_power_nonnegative //.
by rewrite mulr_ge0 ?exprn_ge0 // ltW.
Qed.

(** Source for [gms_decay_scale]: the estimate [eq:decay:mean] of
    blueprint lemma [lem:decay]: Gilbarg and Trudinger (2001), (7.45),
    p. 164, and Hölder's inequality, (7.7), p. 146. *)
Lemma gms_decay_scale s : 0 < s -> s <= s0 ->
  L s 1 f /\ exists a : R, N s 1 (fun z => `|f z - a|) <= Phi s * mass s.
Proof.
move=> hs hss0.
have [hLW hNW] := hW hs hss0.
have hsr : 0 < s < r0 by rewrite hs /=; exact: le_lt_trans hss0 hs0r.
have [a [_ [hLc hNc]]] :=
  gt_7_45_weak_interior_ball_mean_poincare hn hp hsr hf hw hLW.
have hLf := (@gt_ball_lp_restriction R n c p s r0 f (ltW hp)
  (ltW (le_lt_trans hss0 hs0r)) hf).1.
have hL1f := gt_7_5_finite_mass_lone (hM s) hp (ltW (hmass hs))
  (hmassE hs) hLf.
split; first exact: hL1f.
exists (a / mass s).
have hL1 := gt_7_5_finite_mass_lone (hM s) hp (ltW (hmass hs)) (hmassE hs) hLc.
have [b [hb hbB]] := gt_7_5_finite_mass_lone_bound (hM s) hp
  (ltW (hmass hs)) (hmassE hs) hLc.
have hNb := total_lone_norm_from_absolute_integral (hM s) hLc.2.1 hb.
have [_ hAbs] := gms_lone_absolute (hM s) hL1.
rewrite hAbs /finite_total_scalar_lp_norm hNb /=.
apply: le_trans (ler_norm b) _; apply: le_trans hbB _.
have hrp := real_power_nonnegative (mass s) (finite_conjugate_exponent p)^-1.
apply: le_trans (ler_wpM2l hrp hNc) _.
have h2 : 0 <= 2 ^+ n * s :> R by rewrite mulr_ge0 ?exprn_ge0 // ltW.
apply: le_trans (ler_wpM2l hrp (ler_wpM2l h2 hNW)) _.
have hid := gms_holder_exponent_identity (hmass hs) (mulr_ge0 ht (ltW hs)) hp.
by rewrite mulrCA hid /Phi !mulrA lexx.
Qed.

Let hsubL a d : 0 < a -> L a 1 f -> L a 1 (fun z => `|f z - d|).
Proof.
move=> ha hL.
exact: (gms_lone_recentre (hM a) (ltW (hmass ha)) (hmassE ha) d d hL).1.
Qed.

Let hrestr a b g : 0 < a -> a <= b -> L b 1 g -> L a 1 g /\ N a 1 g <= N b 1 g.
Proof.
move=> ha hab hg.
exact: (@gt_ball_lp_restriction R n c 1 a b g (lexx _) hab hg).
Qed.

Let hmass2 s : 0 < s -> mass s = 2 ^+ n * mass (s / 2).
Proof.
by move=> hs; rewrite mulrCA -exprMn [2 * _]mulrC divfK ?pnatr_eq0.
Qed.

Let hPhiS s : 0 < s -> Phi (s / 2) = theta * Phi s.
Proof.
move=> hs.
have e2 : (2 : R) ^+ n = 2 ^+ n.-1 * 2 by rewrite -exprSr prednK.
have hQ : 0 <= t * s / mass s :=
  divr_ge0 (mulr_ge0 ht (ltW hs)) (ltW (hmass hs)).
have e : t * (s / 2) / mass (s / 2) = 2 ^+ n.-1 * (t * s / mass s).
  have h2n : (2 : R) ^+ n.-1 != 0 by rewrite expf_neq0 // pnatr_eq0.
  have hom : omega != 0 by rewrite gt_eqF.
  have hsn : (s / 2) ^+ n != 0 by rewrite expf_neq0 // gt_eqF // divr_gt0.
  rewrite [mass s]hmass2 // e2; field.
  by rewrite hsn hom h2n.
rewrite /Phi /theta e real_power_product ?exprn_ge0 //.
by rewrite e2; field.
Qed.

Let htheta0 : 0 < theta.
Proof.
by rewrite /theta mulr_gt0 ?invr_gt0 // real_power_strictly_positive //
  exprn_gt0.
Qed.

Let htheta1 : theta < 1.
Proof.
have hp0 : 0 < p := lt_trans ltr01 hp.
have hd : 0 < p - n.-1%:R by rewrite subr_gt0.
have h1 : 1 < real_power 2 (p - n.-1%:R).
  have := real_power_strict_monotone ler01 (ltr1n R 2) hd.
  by rewrite real_power_one_base.
have h2 : (2 : R) ^+ n.-1 < real_power 2 p.
  have e : real_power 2 p = real_power 2 n.-1%:R * real_power 2 (p - n.-1%:R).
    by rewrite -real_power_add_exponents_positive // addrC subrK.
  by rewrite e real_power_natural_exponent // ltr_pMr ?exprn_gt0.
have hpi : 0 < p^-1 by rewrite invr_gt0.
have h3 := real_power_strict_monotone (exprn_ge0 n.-1 (ler0n R 2)) h2 hpi.
rewrite real_power_root_cancel // in h3.
by rewrite /theta mulrC ltr_pdivrMr // mul1r.
Qed.

Let alpha := gms_holder_exponent n p.

Let halpha : 0 < alpha.
Proof.
have hp0 : 0 < p := lt_trans ltr01 hp.
by rewrite /alpha /gms_holder_exponent subr_gt0 ltr_pdivrMr // mul1r.
Qed.

Let hPhiE s : 0 < s ->
  Phi s = 2 ^+ n * real_power (t / omega) p^-1 * real_power s alpha.
Proof.
move=> hs.
have hp0 : 0 < p := lt_trans ltr01 hp.
have hs0' : 0 <= s := ltW hs.
have hsn : 0 < s ^+ n := exprn_gt0 n hs.
have e1 : t * s / mass s = t / omega * (s / s ^+ n).
  have hom : omega != 0 by rewrite gt_eqF.
  have hsn' : s ^+ n != 0 by rewrite gt_eqF.
  by field; rewrite hom hsn'.
have hto : 0 <= t / omega by rewrite divr_ge0 // ltW.
have hss : 0 <= s / s ^+ n by rewrite divr_ge0 // ltW.
have e2 : real_power (s ^+ n) p^-1 = real_power s (n%:R * p^-1).
  rewrite -real_power_natural_exponent //.
  by rewrite real_power_positive_iterate // ?invr_gt0 // ltr0n.
have hn1 : (n%:R : R) = n.-1%:R + 1 by rewrite natr1 prednK.
have e3 : real_power s alpha * real_power s (n%:R * p^-1) =
    s * real_power s p^-1.
  rewrite -real_power_add_exponents_positive //.
  have -> : alpha + n%:R * p^-1 = 1 + p^-1.
    rewrite /alpha /gms_holder_exponent hn1.
    have hpn0 : p != 0 by rewrite gt_eqF.
    by field.
  by rewrite real_power_add_exponents_positive // real_power_one_exponent.
have hsq : 0 < real_power s (n%:R * p^-1) := real_power_strictly_positive _ hs.
rewrite /Phi e1 real_power_product // (real_power_division _ hs0' hsn) e2.
have e4 : s * (real_power s p^-1 / real_power s (n%:R * p^-1)) =
    real_power s alpha.
  by rewrite mulrA -e3 mulfK // gt_eqF.
rewrite -e4; ring.
Qed.

Let sj (j : nat) := s0 / 2 ^+ j.
Let A := (theta + 2 ^+ n) * Phi s0.
Let K := 2 ^+ n * (Phi s0 + A / (1 - theta)).

Let hsj j : 0 < sj j.
Proof. by rewrite divr_gt0 // exprn_gt0. Qed.

Let hsj0 j : sj j <= s0.
Proof.
rewrite /sj ler_pdivrMr ?exprn_gt0 //; apply: ler_peMr (ltW hs0) _.
by rewrite exprn_ege1 // ler1n.
Qed.

Let hsjS j : sj j.+1 = sj j / 2.
Proof. by rewrite /sj exprSr invfM mulrA. Qed.

Let hPhij j : Phi (sj j) = theta ^+ j * Phi s0.
Proof.
elim: j=> [|j ih]; first by rewrite /sj expr0 divr1 mul1r.
by rewrite hsjS hPhiS // ih exprS mulrA.
Qed.

Let hK : 0 <= K.
Proof.
have h1t : 0 < 1 - theta by rewrite subr_gt0.
have hA : 0 <= A.
  by rewrite mulr_ge0 ?hPhi0 // addr_ge0 ?exprn_ge0 // ltW.
by rewrite mulr_ge0 ?exprn_ge0 // addr_ge0 ?hPhi0 // divr_ge0 // ltW.
Qed.

(** Source for [gms_decay_dyadic]: blueprint lemma [lem:decay]: the
    dyadic means converge geometrically, equations [eq:decay:step] and
    [eq:decay:limit]; the oscillation around their limit decays like
    [theta^j] on the scales between [s0 2^(-j-1)] and [s0 2^(-j)]. *)
Lemma gms_decay_dyadic : exists y : R, forall (j : nat) (s : R),
  0 < s -> sj j.+1 < s -> s <= sj j ->
  L s 1 (fun z => `|f z - y|) /\
  N s 1 (fun z => `|f z - y|) <= K * theta ^+ j * mass s.
Proof.
have hch j : exists a, N (sj j) 1 (fun z => `|f z - a|) <=
    Phi (sj j) * mass (sj j).
  exact: (gms_decay_scale (hsj j) (hsj0 j)).2.
have [m hm] := choice hch.
have hL1 j : L (sj j) 1 f := (gms_decay_scale (hsj j) (hsj0 j)).1.
have hA : 0 <= A by rewrite mulr_ge0 ?hPhi0 // addr_ge0 ?exprn_ge0 // ltW.
have hstep j : `|m j.+1 - m j| <= A * theta ^+ j.
  have hs' := hsj j.+1; have hs := hsj j.
  have hs's : sj j.+1 <= sj j.
    rewrite hsjS ler_pdivrMr //; apply: ler_peMr (ltW hs) _.
    by rewrite ler1n.
  have hL1' := (hrestr hs' hs's (hL1 j)).1.
  have hgap := gms_lone_constant_gap (hM (sj j.+1)) (ltW (hmass hs'))
    (hmassE hs') (m j.+1) (m j) hL1'.
  have [_ hr] := hrestr hs' hs's (hsubL (m j) hs (hL1 j)).
  have hmj := hm j; have hmj' := hm j.+1.
  rewrite hmass2 // -hsjS in hmj.
  rewrite hsjS hPhiS // -hsjS in hmj'.
  have hM' := hmass hs'.
  have : `|m j.+1 - m j| * mass (sj j.+1) <=
      ((theta + 2 ^+ n) * Phi (sj j)) * mass (sj j.+1).
    apply: le_trans hgap _.
    rewrite mulrDl mulrDl; apply: lerD; first exact: hmj'.
    apply: le_trans hr _; apply: le_trans hmj _.
    by rewrite mulrCA mulrA lexx.
  rewrite ler_pM2r // hPhij => h.
  by rewrite /A -mulrA [Phi s0 * _]mulrC.
have [y hy] := gms_dyadic_limit hA (ltW htheta0) htheta1 hstep.
exists y=> j s hs hj1 hj2.
have [hLs _] := hrestr hs hj2 (hL1 j).
split; first exact: hsubL y hs hLs.
have [_ hr] := hrestr hs hj2 (hsubL y (hsj j) (hL1 j)).
apply: le_trans hr _.
have [_ hrc] := gms_lone_recentre (hM (sj j)) (ltW (hmass (hsj j)))
  (hmassE (hsj j)) (m j) y (hL1 j).
apply: le_trans hrc _.
have hmj := hm j; rewrite hPhij in hmj.
have hyj := hy j.
have hmsj : mass (sj j) <= 2 ^+ n * mass s.
  rewrite hmass2 // -hsjS ler_pM2l ?exprn_gt0 // ler_pM2l //.
  by rewrite lerXn2r ?nnegrE ?ltW.
have hmsj0 := hmass (hsj j).
have hb1 : N (sj j) 1 (fun z => `|f z - m j|) + `|m j - y| * mass (sj j) <=
    (Phi s0 + A / (1 - theta)) * theta ^+ j * mass (sj j).
  rewrite mulrDl mulrDl; apply: lerD; first by rewrite [Phi s0 * _]mulrC.
  by rewrite ler_pM2r.
apply: le_trans hb1 _.
have hthp : 0 <= theta ^+ j by rewrite exprn_ge0 // ltW.
have h1t : 0 < 1 - theta by rewrite subr_gt0.
have hc0 : 0 <= (Phi s0 + A / (1 - theta)) * theta ^+ j.
  by rewrite mulr_ge0 // addr_ge0 ?hPhi0 // divr_ge0 // ltW.
apply: le_trans (ler_wpM2l hc0 hmsj) _.
have eK : (Phi s0 + A / (1 - theta)) * theta ^+ j * (2 ^+ n * mass s) =
    K * theta ^+ j * mass s by rewrite /K; ring.
by rewrite eK.
Qed.

Let hscale s : 0 < s -> s <= s0 ->
  exists j : nat, sj j.+1 < s /\ s <= sj j.
Proof. exact: gms_dyadic_scale. Qed.

Let hvalue y : (forall (j : nat) (s : R),
    0 < s -> sj j.+1 < s -> s <= sj j ->
    L s 1 (fun z => `|f z - y|) /\
    N s 1 (fun z => `|f z - y|) <= K * theta ^+ j * mass s) ->
  gms_lebesgue_value f c y.
Proof.
move=> hy e he.
have heK : 0 < e / (K + 1) by rewrite divr_gt0 // ltr_wpDl.
have [J hJ] := gms_power_small htheta0 htheta1 heK.
exists (sj J); split; first exact: hsj J.
move=> s hs hsJ.
have hss0 : s <= s0 := le_trans (ltW hsJ) (hsj0 J).
have [j [hj1 hj2]] := hscale hs hss0.
have hJj : (J <= j)%N.
  rewrite leqNgt; apply/negP=> hjJ.
  have : sj J <= sj j.+1.
    rewrite /sj ler_pM2l // lef_pV2 ?posrE ?exprn_gt0 //.
    by rewrite ler_eXn2l ?ltr1n.
  by move=> h; have := lt_le_trans hsJ h; rewrite ltNge (ltW hj1).
have [hLs hNs] := hy j s hs hj1 hj2.
split=> //; apply: le_trans hNs _.
have hth : theta ^+ j <= e / (K + 1) := hJ j hJj.
have hK1 : K * (e / (K + 1)) <= e.
  rewrite mulrA ler_pdivrMr; last exact: ltr_wpDl hK ltr01.
  by rewrite mulrDr mulr1 [e * K]mulrC lerDl ltW.
rewrite ler_pM2r ?hmass //; apply: le_trans _ hK1.
exact: (ler_wpM2l hK).
Qed.

(** Source for [gms_decay_lebesgue_value]: blueprint lemma
    [lem:decay]: the limit of the dyadic means is a Lebesgue value of
    [f] at the centre [c]. *)
Theorem gms_decay_lebesgue_value : exists y : R, gms_lebesgue_value f c y.
Proof. by have [y hy] := gms_decay_dyadic; exists y; exact: hvalue. Qed.

(** Source for [gms_decay_lebesgue_estimate]: blueprint lemma
    [lem:decay], equation [eq:decay:estimate]: the Lebesgue value [y] of
    [f] at [c] satisfies [int_{U(c,s)} |f - y| <= C s^alpha alpha(n) s^n]
    for [0 < s <= s0], with [alpha = 1 - (n - 1)/p] and [C] depending only
    on [n], [p] and [t]; this is the Campanato form of the Hölder estimate
    in Giaquinta, Modica and Souček (1998), vol. II, p. 232, Lemma 1(ii). *)
Theorem gms_decay_lebesgue_estimate : exists y : R,
  gms_lebesgue_value f c y /\ forall s : R, 0 < s -> s <= s0 ->
    L s 1 f /\ L s 1 (fun z => `|f z - y|) /\
    N s 1 (fun z => `|f z - y|) <=
      gms_decay_constant n p t * real_power s alpha * mass s.
Proof.
have [y hy] := gms_decay_dyadic.
exists y; split; first exact: hvalue.
move=> s hs hss0.
have [j [hj1 hj2]] := hscale hs hss0.
have [hLs hNs] := hy j s hs hj1 hj2.
split; first exact: (gms_decay_scale hs hss0).1.
split=> //; apply: le_trans hNs _.
rewrite ler_pM2r ?hmass //.
have h1t : 0 < 1 - theta by rewrite subr_gt0.
pose kappa := 2 ^+ n * (1 + (theta + 2 ^+ n) / (1 - theta)).
have hkappa : 0 <= kappa.
  have hq : 0 <= (theta + 2 ^+ n) / (1 - theta).
    exact: divr_ge0 (addr_ge0 (ltW htheta0) (exprn_ge0 _ (ler0n _ 2)))
      (ltW h1t).
  by rewrite mulr_ge0 ?exprn_ge0 // addr_ge0.
have eK : K * theta ^+ j = kappa * Phi (sj j).
  by rewrite hPhij /K /A /kappa; field; rewrite gt_eqF.
have h2s : sj j <= 2 * s.
  by rewrite hsjS in hj1; move: hj1; rewrite ltr_pdivrMr // mulrC => /ltW.
have hsa : real_power (sj j) alpha <= real_power 2 alpha * real_power s alpha.
  rewrite -real_power_product ?ler0n //; last exact: ltW hs.
  exact: real_power_monotone (ltW (hsj j)) h2s halpha.
have hto := real_power_nonnegative (t / omega) p^-1.
have hC : gms_decay_constant n p t =
    kappa * (2 ^+ n * real_power (t / omega) p^-1) * real_power 2 alpha.
  by [].
rewrite eK hPhiE // hC.
have h2P : 0 <= 2 ^+ n * real_power (t / omega) p^-1.
  exact: mulr_ge0 (exprn_ge0 _ (ler0n _ 2)) hto.
apply: le_trans (ler_wpM2l hkappa (ler_wpM2l h2P hsa)) _.
by rewrite !mulrA lexx.
Qed.

End Decay.
