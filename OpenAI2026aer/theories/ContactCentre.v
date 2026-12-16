(** OpenAI (2026), Lemma 4.1. Periodicity and the large
    scale estimates needed for the one-dimensional factor.
    They follow by comparing positive partial sums. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground TopologicalProductMaps
  RealCurveDerivativeUP RealCurveDerivativeLaws RealDerivativeContinuity
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives
  ScalarAbsoluteValueCurve FlatPolynomialPositiveDifferential
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound FlatChainsModNuRealLimits.
From OpenAI2026aer Require Import ContactScalar ContactFactors ContactLattice
  ContactStretch ContactSeries ContactTail ContactRegular.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Centre.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation G := (@aer_contact_scalar R).
Variables a l : R.
Local Notation S := (@aer_contact_symmetric R l).
Local Notation limr := (@aer_contact_limit R).
Variable f : line * line -> line.
Hypothesis ap : 0 < a.
Hypothesis lp : 0 < l.
Hypothesis per : @aer_contact_periodisation R a l G f.

Local Lemma scalar_limit x s :
    limr (fun i => S i x (Num.max (a/2) s)) (f (x,s)).
Proof.
exact (@aer_contact_periodisation_point R a l ap G f per x s).
Qed.

Local Lemma actual x s : a <= s -> limr (fun i => S i x s) (f (x,s)).
Proof.
move=> as'; have h : a/2 <= s.
  apply: le_trans _ as'; have := ap; lra.
by have := scalar_limit x s; rewrite (max_r h).
Qed.

Local Lemma next (u : nat -> R) b :
    limr u b -> limr (fun i => u i.+1) b.
Proof.
move=> cv e ep; have [n bound] := cv e ep.
exists n=> i ni; exact (bound _ (leq_trans ni (leqnSn i))).
Qed.

Local Lemma constant (c : R) : limr (fun _ => c) c.
Proof. by move=> e ep; exists 0%N=> i _; rewrite subrr normr0. Qed.

(** Source for [aer_contact_periodic_step]: blueprint ct:new-periodised.
    Both inequalities follow by increasing the order on one
    side of the comparison before taking limits. *)
Lemma aer_contact_periodic_step x s : f (x+l,s) = f (x,s).
Proof.
have pos : 0 < Num.max (a/2) s.
  rewrite lt_max; apply/orP; left; by rewrite divr_gt0.
have h n := @aer_contact_symmetric_interlace R l _ pos n x.
apply: le_anti; apply/andP; split.
- exact (@nu_eps_le R _ _ _ _ (fun n => (h n).1)
    (scalar_limit _ _) (next (scalar_limit _ _))).
- exact (@nu_eps_le R _ _ _ _ (fun n => (h n).2)
    (scalar_limit _ _) (next (scalar_limit _ _))).
Qed.

(** Source for [aer_contact_periodic_int]: blueprint ct:new-conventions.
    Every integer multiple of l is a period. *)
Theorem aer_contact_periodic_int (z : int) x s :
    f (x+z%:~R * l,s) = f (x,s).
Proof.
have many n y : f (y+n%:R * l,s) = f (y,s).
  elim: n=> [|n ih]; first by rewrite mul0r addr0.
  by rewrite -natr1 mulrDl mul1r addrA aer_contact_periodic_step ih.
case: z=> [n|n]; first exact (many n x).
rewrite NegzE intrN mulNr.
have h := many n.+1 (x-n.+1%:R * l).
rewrite subrK in h; exact (esym h).
Qed.

(** Source for [aer_contact_coordinate_remainder]: blueprint ct:new-conventions.
    The chosen representative lies in the half-open interval. *)
Lemma aer_contact_coordinate_remainder (x : R) :
    0 <= x - (Num.floor (x/l))%:~R * l < l.
Proof.
have /andP[lo hi] := Num.Theory.floor_itv (x/l).
rewrite intrD mulr1z ltr_pdivrMr // mulrDl mul1r in hi.
rewrite ler_pdivlMr // in lo.
by apply/andP; split; lra.
Qed.

(** Source for [aer_contact_scalar_oscillation]: blueprint ct:new-periodised.
    At scale s the oscillation from the value at zero is at
    most the reciprocal of s. *)
Theorem aer_contact_scalar_oscillation x s :
    a <= s -> `|f (x,s)-f (0,s)| <= s^-1.
Proof.
move=> as'.
pose z := Num.floor (x/l).
pose y := x - z%:~R * l.
have [yp yl] := andP (aer_contact_coordinate_remainder x).
have eq : f (x,s) = f (y,s).
  by have := aer_contact_periodic_int z y s; rewrite /y subrK.
rewrite eq ler_norml.
have diff := @nu_eps_affine R _ _ _ _ 1 (@actual y s as') (@actual 0 s as').
have bound n : -s^-1 <= 1 * S n y s - S n 0 s <= s^-1.
  rewrite mul1r -ler_norml.
  exact (@aer_contact_symmetric_difference R l s (lt_le_trans ap as')
    lp n y yp (ltW yl)).
have c := @aer_contact_limit_bound R _ _ _ _ diff
  (ex_intro _ 0%N (fun n _ => bound n)).
by rewrite mul1r in c.
Qed.

(** Source for [aer_contact_centre_positive]: blueprint ct:new-periodised.
    The central term supplies a positive lower bound. *)
Lemma aer_contact_centre_positive s : a <= s -> 0 < f (0,s).
Proof.
move=> as'; have sp := lt_le_trans ap as'.
have le n : G 0 s <= S n 0 s.
  elim: n=> [|n ih]; first by rewrite aer_contact_symmetric_zero.
  rewrite (@aer_contact_symmetric_centre R l s n).
  apply: le_trans ih _; rewrite lerDl.
  exact (mulr_ge0 (ler0n _ _) (ltW (@aer_contact_scalar_positive R _ _ sp))).
have h := @nu_eps_le R _ _ _ _ le (constant _) (@actual _ _ as').
exact (lt_le_trans (@aer_contact_scalar_positive R _ _ sp) h).
Qed.

(** Source for [aer_contact_centre_stretch]: blueprint ct:new-periodised.
    All scales Na give a uniform bound. No integral formula
    for the limiting constant is required. *)
Theorem aer_contact_centre_stretch (N : nat) :
    (0 < N)%N -> f (0,N%:R*a) <= f (0,a) + 2 * a^-1.
Proof.
move=> np.
have gt : a <= N%:R*a.
  rewrite -[leLHS]mul1r; apply: (ler_wpM2r (ltW ap)).
  by rewrite ler1n.
have left : limr (fun i => S (i*N)%N 0 (N%:R*a)) (f (0,N%:R*a)).
  move=> e ep; have [n bound] := @actual 0 _ gt e ep.
  exists n=> i ni; apply: bound; apply: leq_trans ni _.
  exact (@leq_pmulr i N np).
have right := @nu_eps_add R _ _ _ _ (@actual 0 a (lexx _))
  (constant (2*a^-1)).
exact (@nu_eps_le R _ _ _ _
  (fun n => @aer_contact_stretch R l lp a N n ap np) left right).
Qed.
End Centre.
