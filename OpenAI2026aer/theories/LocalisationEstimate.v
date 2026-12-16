(** OpenAI (2026), Lemma 4.2. Localisation of the signed
    convolution on a compact set of representatives. *)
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
From OpenAI2026aer Require Import GaussianKernel ContactCell LocalisationImage LocalisationTail
  LocalisationCost LocalisationAction LocalisationSeries LocalisationWeight
  ContactAction ContactProbability ContactRadon.
From Federer Require Import MeasureUP RadonMeasureUP CompactSupportFunctionUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From Federer Require Import CompactMaximum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section LocalisationEstimate.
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
Section Fixed.
Variable Y : metricType R.
Variable j : Y -> X.
Variable tau : set Y -> \bar R.
Local Notation B := (@radon_value R Y tau).
Hypotheses (cy : compact (@setT Y)) (cj : continuous j)
  (mt : is_measure tau) (rt : is_radon_measure tau).

(** Source for [aer_localisation_translate]: blueprint ct:localization.
    Continuity and nonnegativity of the translated test give the sign
    of the convolution with the auxiliary measure. *)
Lemma aer_localisation_translate (g : X -> line) (x : X) :
  continuous g -> (forall y, 0 <= g y) ->
  continuous (fun p => g (x-j p)) /\ 0 <= B (fun p => g (x-j p)).
Proof.
move=> cg gp.
have test : continuous (fun p => g (x-j p)).
  move=> p; exact (@continuous_comp Y X line (fun z => x-j z) g p
    (@continuousB R X Y (fun _ => x) j p (@cst_continuous Y X x p) (@cj p)) (cg _)).
split=> //.
exact (radon_value_nonnegative mt rt (aer_contact_test cy test) (fun _ => gp _)).
Qed.
End Fixed.

Variables C D k : R.
Hypotheses (cp : 0 <= C) (kp : 0 < k).
Variable h : X -> line.
Hypotheses (ch : continuous h) (ph : forall x z, h (x+v 1 z) = h x)
  (h1 : forall x, nonnegative_sum setT (fun z : lattice =>
    (G 1 (x+v 1 z))%:E) = (h x)%:E).

(** Source for [aer_localisation_estimate]: blueprint
    eq:ct:localized-source. The constant may be chosen before the
    mass, the radius, the period, the weight and the centre. *)
Theorem aer_localisation_estimate :
  exists c : R, 0 < c /\ forall (Y : metricType R) (j : Y -> X) (A : (Y -> R) -> R)
    (tau : set Y -> \bar R) (m : R),
    compact (@setT Y) -> continuous j -> @aer_contact_action R Y setT A m ->
    is_measure tau -> is_radon_measure tau ->
    (forall f : Y -> line, continuous f -> `|A f| <= C * radon_value tau (fun x => `|f x|)) ->
    forall r l s t e d : R,
    0 < r -> k*r <= l -> 1 <= t -> 0 < e -> e <= 1 ->
    0 < s -> s <= c * e^+2 * r / t^+2 ->
    0 < d -> radon_value tau (fun _ => 1) <= d*r^+n * E (D*t) ->
    forall w g : X -> line, continuous w -> continuous g ->
    (forall x, 0 <= w x <= 1) -> (forall x z, w (x+v l z) = w x) ->
    (forall x y, `|w y-w x| <= mdist x y / r) ->
    (forall y, 0 <= g y) ->
    (forall x, nonnegative_sum setT (fun z : lattice =>
      (G s (x+v l z))%:E) = (g x)%:E) ->
    forall x, let f := fun y => g (x-j y) in
      A (fun y => w (j y)*f y) - e*(radon_value tau f+d) <=
      w x*A f - (e/2)*(radon_value tau f+d).
Proof.
have [M [mp bound]] := @aer_localisation_period_bound R n h ch ph.
pose b := 1/4/(1+C).
have bp : 0 < b by rewrite /b divr_gt0 ?divr_gt0 ?ltr0n //; move: cp; lra.
have cb : C*b <= 1/4.
  have den : 0 < 1+C by move: cp; lra.
  by rewrite /b mulrA ler_pdivrMr //; lra.
have [c [cp' job]] := @aer_localisation_cost R n C M b D k cp mp bp kp.
exists c; split=> // Y j A tau m cy cj act mt rt dom r l s t e d rp kl t1 ep e1 sp small dp budget
  w g cw cg range per lip gp gs x.
pose mass := radon_value tau (fun _ => 1).
have [sr sl high] := job r l s t e d mass rp kl t1 ep e1 sp small dp budget.
pose u := fun y : Y => w (j y).
pose f := fun y : Y => g (x-j y).
have cu : continuous u by move=> y; exact (@continuous_comp Y X line j w y (cj y) (cw _)).
have [cf pos] := @aer_localisation_translate Y j tau cy cj mt rt g x cg gp.
pose a := C*((s^+n)^-1 * E (-((b*e*(r/s))^+2/4)))*M.
have le y : C* `|u y-w x|*f y <= e/4*f y + a.
  exact (@aer_localisation_series R n l r s b e C M w rp sp sl bp ep cp cb
    range per lip g h gs h1 bound x (j y)).
have err := @aer_localisation_commutator R Y cy A tau C m act mt rt dom
  u f (w x) (e/4) a cu cf (fun y => gp _) le.
exact (@aer_localisation_source R mass (radon_value tau f) e d a _ _ _ pos ep dp err high).
Qed.
End LocalisationEstimate.
