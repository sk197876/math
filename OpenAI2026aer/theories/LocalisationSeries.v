(** OpenAI (2026), Lemma 4.2. The oscillation estimate
    for the full periodised kernel. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP.
From Federer Require Import NonnegativeSum NonnegativeSumScale NonnegativeSumAdd.
From OpenAI2026aer Require Import GaussianKernel ContactCell LocalisationImage
  LocalisationSum LocalisationWeight.
From Federer Require Import CompactMaximum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section LocalisationSeries.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation G s := (@aer_gaussian R V 0 s n).
Local Notation d u := (mdist (0 : X) u).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z := (@real_power R (2*pi) (-(n%:R/2))).
Local Notation lattice := {ffun 'I_n -> int}.
Local Notation v := (@aer_contact_lattice_vector R n).
Variables (l r s b e C M : R) (w : X -> R).
Hypotheses (rp : 0 < r) (sp : 0 < s) (ls : 2*s <= l)
  (bp : 0 < b) (ep : 0 < e) (cp : 0 <= C) (small : C*b <= 1/4).
Hypotheses (range : forall x, 0 <= w x <= 1)
  (per : forall x z, w (x+v l z) = w x)
  (lip : forall x y, `|w y-w x| <= mdist x y / r).
Local Notation tail := ((s^+n)^-1 * E (-((b*e*(r/s))^+2/4))).
Variables k h : X -> R.
Hypotheses (ks : forall x, nonnegative_sum setT (fun z : lattice =>
    (G s (x+v l z))%:E) = (k x)%:E)
  (h1 : forall x, nonnegative_sum setT (fun z : lattice =>
    (G 1 (x+v 1 z))%:E) = (h x)%:E)
  (bound : forall x, h x <= M).

(** Source for [aer_localisation_series]: blueprint
    eq:ct:localized-source. The distant translates are compared
    with one sum of period and scale one. *)
Theorem aer_localisation_series (x y : X) :
  C* `|w y-w x|*k (x-y) <= e/4*k (x-y) + C*tail*M.
Proof.
have lp := lt_le_trans (mulr_gt0 (ltac:(by lra) : 0 < (2 : R)) sp) ls.
have hp : 0 <= C*tail.
  apply: mulr_ge0=> //; apply: mulr_ge0; last exact (ltW (real_exponential_positive laws _)).
  by rewrite invr_ge0 exprn_ge0 // ltW.
have [v1 close] := @aer_localisation_weight R n l r w range per lip x y.
apply: (le_trans _ (lerD (lexx _) (ler_wpM2l hp (bound (l^-1 *: (x-y)))))).
apply: (@aer_localisation_sum R lattice _ _ _ _ _ _ _ _ _
  (ks (x-y)) (h1 (l^-1 *: (x-y))) (mulr_ge0 cp (normr_ge0 _))
  (ltac:(by move: ep; lra) : 0 <= e/4) hp).
- move=> z; exact (ltW (@aer_gaussian_positive R V 0 s n sp _)).
- move=> z; exact (ltW (@aer_gaussian_positive R V 0 1 n ltr01 _)).
move=> z.
rewrite -(@aer_localisation_rescale R n l (x-y) z lp).
exact (@aer_localisation_oscillation R n l r s b e C `|w y-w x| (x-y+v l z)
  rp sp ls bp ep cp small (normr_ge0 _) v1 (close z)).
Qed.
End LocalisationSeries.
