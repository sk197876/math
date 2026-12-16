(** OpenAI (2026), Lemma 7.1. Paying for increments at the initial scale *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom Bilinear NormRegularity NormDifferentialUP
  NormClassOneUP NormDifferentialLocal NormDifferentialChain NormDifferentialLinear
  NormDifferentialDirectional NormDifferentialFiniteCalculus ProductInnerDifferential NormHigherDifferentialUP
  NormHigherDifferentialFields NormHigherDifferentialUnique NormCompactFunctionBound
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearZero
  ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  ConcatenatedFamilies MultilinearArguments MultilinearSuccessorArguments
  NormMetric.
From Federer Require Import NormClassHigherFields NormRegularityOperations NormRegularityLocal
  NormHigherDifferentialLocal NormHigherDifferentialArithmetic NormHigherDifferentialConstant
  NormHigherDifferentialFiniteSums.

From Federer Require Import NormAffineDomainDifferentials.
From OpenAI2026aer Require Import GluedJet BaseDilation FitTranslate DescentScale FitFamily.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitInitialJet.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY gx gy).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY gx gy).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY gx gy).
Local Notation law := (fun j => @ContinuousMultilinear.laws R j X Y NX NY gx gy).
Local Notation HD := (@has_norm_higher_differential R X Y NX Z ev ZN).
Local Notation gb i := (continuous_multilinear_norm_is_norm gy (law i)).


Variables (A : set X) (f : X -> Y) (k : nat).
Local Notation jet := (@aer_glued_jet R X Y NX NY gx gy).


(** Source for [aer_fit_power_drop]: blueprint ce:fit.
    Reducing an exponent increases a power of a number in
    the unit interval. *)
Lemma aer_fit_power_drop (t : R) i h :
  0 <= t <= 1 -> (i <= h)%N -> t^+h <= t^+i.
Proof.
move=> /andP[tp small] low.
rewrite -(subnK low) exprD.
apply: ler_piMl; first exact (exprn_ge0 _ tp).
by move: (lerXn2r (h-i)%N tp ler01 small); rewrite expr1n.
Qed.

(** Source for [aer_fit_jet_enlarge]: blueprint ce:fit.
    Losing the top power of the ratio of the two radii
    pays for all derivative orders at once. *)
Lemma aer_fit_jet_enlarge (g : X -> Y) r s C D :
  0 < r <= s -> 0 <= D -> C <= D*(r/s)^+k ->
  jet A g k r C -> jet A g k s D.
Proof.
move=> /andP[rp low] dp size [cf bounds]; split=> // i ik x ax z dz.
have sp := lt_le_trans rp low.
have ratio : 0 <= r/s <= 1.
  by rewrite (divr_ge0 (ltW rp) (ltW sp)) ler_pdivrMr // mul1r.
apply: le_trans (bounds i ik x ax z dz) _.
rewrite ler_pdivrMr ?exprn_gt0 //.
have eqn : D/s^+i*r^+i = D*(r/s)^+i by rewrite exprMn exprVn; ring.
rewrite eqn; exact (le_trans size (ler_wpM2l dp (aer_fit_power_drop ratio ik))).
Qed.

Variables (s K C D M : R) (j : nat).
Local Notation r := (aer_scale_radius 2 s).
Local Notation b n := (M*(r n/s)^+j).
Local Notation pay n := (K*D*C*s*(M/(2^+n))).
Hypotheses (sp : 0 < s) (kp : 1 <= K) (cp : 0 <= C) (dp : 0 <= D)
  (mp : 0 <= M) (high : (k <= j)%N).

(** Source for [aer_fit_jet_payment]: blueprint ce:fit.
    The extra factor of the fitting radius makes the
    derivative costs summable. *)
Lemma aer_fit_jet_payment n :
  K*r n*(D*(C*b n)) <= pay n*(r n/s)^+k.
Proof.
have /andP[rp low] := @aer_fit_radius R s sp n.
have ratio : 0 <= r n/s <= 1.
  by rewrite (divr_ge0 (ltW rp) (ltW sp)) ler_pdivrMr // mul1r.
have pos : 0 <= pay n.
  have kp0 := le_trans ler01 kp.
  exact (mulr_ge0 (mulr_ge0 (mulr_ge0 (mulr_ge0 kp0 dp) cp) (ltW sp))
    (divr_ge0 mp (exprn_ge0 _ (ler0n R 2)))).
apply: le_trans _ (ler_wpM2l pos (aer_fit_power_drop ratio high)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; rewrite /r /aer_scale_radius; ring.
Qed.

(** Source for [aer_fit_initial_jet]: blueprint ce:fit.
    This estimate applies to a whole rescaled increment.
    Its bound on the initial scale decreases geometrically. *)
Theorem aer_fit_initial_jet n y :
  jet setT f k 1 (D*(C*b n)) ->
  (forall z, A z -> norm_domain_interior NX A z) ->
  jet A (fun z => K*r n *: f ((K*r n)^-1 *: (z-y))) k s (pay n).
Proof.
move=> bounds inside.
have /andP[rp low] := @aer_fit_radius R s sp n.
have kp0 := le_trans ler01 kp.
have length : 0 < K*r n by rewrite mulr_gt0 //; exact (lt_le_trans ltr01 kp).
have fine := @aer_fit_increment_jet R X Y NX NY gx gy setT f k 1 _ (K*r n)
  y A length bounds (fun _ _ => I) inside.
rewrite mulr1 in fine.
have room : 0 < r n <= K*r n by rewrite rp -[r n in leLHS]mul1r ler_pM2r.
have nonneg : 0 <= K*r n*(D*(C*b n)).
  exact (mulr_ge0 (ltW length) (mulr_ge0 dp (mulr_ge0 cp
    (mulr_ge0 mp (exprn_ge0 _ (divr_ge0 (ltW rp) (ltW sp))))))).
have large : 0 <= pay n.
  exact (mulr_ge0 (mulr_ge0 (mulr_ge0 (mulr_ge0 kp0 dp) cp) (ltW sp))
    (divr_ge0 mp (exprn_ge0 _ (ler0n R 2)))).
have narrow := aer_glued_jet_monotone fine room nonneg (le_refl _).
exact (aer_fit_jet_enlarge (aer_fit_radius sp n) large (aer_fit_jet_payment n) narrow).
Qed.
End FitInitialJet.
