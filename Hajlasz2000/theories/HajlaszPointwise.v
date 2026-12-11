(** Hajłasz (2000), proof of Lemma 10, p. 236: the pointwise
    inequality |u(x) - u(y)| <= C |x-y| (M|Du|(x) + M|Du|(y)) of
    Bojarski and Hajłasz, here on the sets E_t of the blueprint with
    (M|Du|^p)^(1/p) in place of M|Du|, derived from the Poincaré
    inequality of Gilbarg and Trudinger (2001), (7.45), p. 164, by
    telescoping the means on the balls U(x, 2^-k s) (blueprint,
    Lemmas 3.2 and 3.3). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP NormMetric NormDifferentialUP
  HilbertFormCompactness EuclideanLebesgueDimensions InnerNormedTopology
  MeasureUP MeasureRestriction MeasureIntegralUP SummableRealFunctionUP
  TotalScalarLpUP.
From GT2001 Require Import WeakDerivative SobolevCoordinateMultiindices
  SobolevTraceGradientApproximation.
From Hajlasz2000 Require Import HajlaszBallMeans HajlaszLebesguePoints.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Pointwise.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Variable hU : forall x : XT, setT x -> norm_domain_interior NX setT x.
Variables (p : R) (u : X -> R) (w : 'I_n -> X -> R).
Hypotheses (hn : (0 < n)%N) (hp : 1 < p).
Hypothesis hu : total_scalar_lp (measure_restrict Leb (setT : set T)) p%:E u.
Hypothesis hw : forall i : 'I_n,
  total_scalar_lp (measure_restrict Leb (setT : set T)) p%:E (w i) /\
  has_weak_derivative hU (gt_one_coordinate_multiindex i) u (w i).
Local Notation B c s := (hajlasz_ball c s).
Local Notation mu c s := (measure_restrict Leb (B c s)).
Local Notation Int c s f a :=
  (is_measure_integral (mu c s) (real_total_integrand f) a%:E).
Local Notation mass s := (@hajlasz_ball_mass R n s).
Local Notation Wl := (fun x => NX ([ffun i => w i x] : X)).
Local Notation Max t x := (@hajlasz_maximal_bound R n p Wl t x).
Local Notation poincare := (hajlasz_ball_poincare hn hp hu hw).
Local Notation compare := (hajlasz_ball_mean_compare hn hp hu hw).

Let eq_ler (a b : R) : a = b -> a <= b. Proof. by move=> ->. Qed.

(** Source for [hajlasz_mean_telescoping]: Hajłasz (2000), proof
    of Lemma 10, p. 236, with the Poincaré inequality of Gilbarg
    and Trudinger (2001), (7.45), p. 164, on the balls U(x, 2^-k s)
    and the Lebesgue point property of Federer 2.9.9, pp. 156–157;
    blueprint, Lemma 3.2. *)
Lemma hajlasz_mean_telescoping (x : T) t s a :
  hajlasz_lebesgue_point u x -> Max t x -> 0 < s -> Int x s u a ->
  `|u x-a/mass s| <= 2^+(2*n+2)*t*s.
Proof.
move=> hx hMx hs ha.
pose r k := s/2^+k.
have hr k : 0 < r k by rewrite /r divr_gt0 // exprn_gt0.
have hrS k : r k = 2*r k.+1.
  rewrite /r exprS; field.
  by rewrite expf_neq0 // pnatr_eq0.
have hex k : exists b, Int x (r k) u b.
  by have [b [hb _]] := poincare x (hr k); exists b.
have [A hA] := choice hex.
pose m k := A k/mass (r k).
pose K : R := 2^+(2*n+1).
have hstep k : `|m k-m k.+1| <= K*t*r k.
  have hrk := hr k.+1.
  have hle : r k.+1 <= r k by rewrite (hrS k) ler_peMl ?ler1n // ltW.
  have hle2 : r k <= 2*r k.+1 by rewrite (hrS k).
  have hsub : B x (r k.+1) `<=` B x (r k).
    by move=> z /= hz; exact: lt_le_trans hz hle.
  exact: (compare hrk hle hle2 hsub hMx hMx (hA k) (hA k.+1)).
have hKt : 0 <= K*t.
  have h := le_trans (normr_ge0 _) (hstep 0%N).
  by rewrite pmulr_lge0 in h.
have hsum k : `|m 0%N-m k| <= 2*K*t*s-2*K*t*r k.
  elim: k=> [|k ih].
    by rewrite subrr normr0 /r expr0 divr1 subrr.
  apply: le_trans (ler_distD (m k) _ _) _.
  apply: le_trans (lerD ih (hstep k)) _.
  by rewrite (hrS k); apply: eq_ler; ring.
have hbound k : `|m 0%N-m k| <= 2*K*t*s.
  apply: le_trans (hsum k) _.
  rewrite lerBlDr lerDl -!mulrA mulr_ge0 // mulrA.
  exact: mulr_ge0 hKt (ltW (hr k)).
have hm0 : m 0%N = a/mass s.
  have h0 := hA 0%N.
  have e0 : r 0%N = s by rewrite /r expr0 divr1.
  rewrite e0 in h0; rewrite /m e0; congr (_/_).
  exact: hajlasz_ball_integral_unique h0 ha.
apply/ler_addgt0Pr=> eta heta.
have [d [hd hD]] := hajlasz_lebesgue_point_mean (ltW hp) hu hx heta.
have [k hk] : exists k : nat, s/d < 2^+k.
  exists (Num.bound (s/d)).
  apply: lt_trans (archi_boundP _) _; first by rewrite divr_ge0 ?ltW.
  by rewrite -natrX ltr_nat ltn_expl.
have hrd : r k < d.
  by rewrite /r ltr_pdivrMr ?exprn_gt0 // mulrC -ltr_pdivrMr.
have hmk := hD (r k) (A k) (hr k) hrd (hA k).
rewrite -hm0 [2^+_*_*_](_ : _ = 2*K*t*s); last first.
  by rewrite /K addnS exprS; ring.
apply: le_trans (ler_distD (m k) _ _) _.
rewrite addrC distrC.
apply: lerD (hbound k) _.
by rewrite distrC; exact: hmk.
Qed.

(** Source for [hajlasz_pointwise_inequality]: the pointwise
    inequality in Hajłasz (2000), proof of Lemma 10, p. 236, with
    the constant 2^(2n+4) and with (M|Du|^p)^(1/p) in place of M|Du|;
    blueprint, Lemma 3.3. *)
Lemma hajlasz_pointwise_inequality (x y : T) t :
  hajlasz_lebesgue_point u x -> hajlasz_lebesgue_point u y ->
  Max t x -> Max t y -> `|u x-u y| <= 2^+(2*n+4)*t*NX (x-y).
Proof.
move=> hx hy hMx hMy.
case: (eqVneq x y)=> [<-|hxy].
  by rewrite !subrr normr0 (real_seminorm_zero GX.1) mulr0.
set r := NX (x-y).
have hr : 0 < r by rewrite /r (real_norm_positive GX.1 GX.2) subr_eq0.
have hr2 : 0 < 2*r by rewrite mulr_gt0.
have hsub : B y r `<=` B x (2*r).
  move=> z /= hz.
  have h := real_seminorm_triangle GX.1 (z-y) (y-x).
  rewrite addrA subrK (real_seminorm_subtract GX.1 y) -/r in h.
  apply: le_lt_trans h _.
  by rewrite mulr2n mulrDl mul1r ltr_leD.
have [a [ha _]] := poincare x hr2.
have [b [hb _]] := poincare y hr.
have hle : r <= 2*r by rewrite ler_peMl ?ler1n // ltW.
have h1 := compare hr hle (lexx _) hsub hMx hMy ha hb.
have h2 := hajlasz_mean_telescoping hx hMx hr2 ha.
have h3 := hajlasz_mean_telescoping hy hMy hr hb.
have e : u x-u y =
    (u x-a/mass (2*r))+(a/mass (2*r)-b/mass r)-(u y-b/mass r).
  by ring.
rewrite e.
apply: le_trans (ler_normB _ _) _.
apply: le_trans (lerD (ler_normD _ _) (lexx _)) _.
apply: le_trans (lerD (lerD h2 h1) h3) _.
have e2 : (2:R)^+(2*n+2) = 2*2^+(2*n+1) by rewrite addnS exprS.
have e4 : (2:R)^+(2*n+4) = 8*2^+(2*n+1).
  rewrite (addnS _ 3) exprS (addnS _ 2) exprS (addnS _ 1) exprS.
  by set q := (2:R)^+(2*n+1); lra.
by rewrite e2 e4; apply: eq_ler; ring.
Qed.
End Pointwise.
