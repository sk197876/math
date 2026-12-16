(** OpenAI (2026), Lemma 4.2. Localisation of the source and
    the two inequalities at every contact. *)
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
From OpenAI2026aer Require Import GaussianKernel ContactCell
  ContactAction ContactProbability ContactRadon ContactConvolution LocalisationContact
  LocalisationConvolution LocalisationEstimate ContactGaussian ContactHeat ContactHeatKernel.
From Federer Require Import TopologicalProductMaps SummableRealFunctionUP
  MeasureSubsetIntegral LebesgueScalarMeasure.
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

Section Localisation.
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
Local Notation kernel := (@aer_contact_gaussian R n).
Local Notation int a b f v0 := (is_measure_subset_integral (@lebesgue_scalar_measure R) `[a,b]
  (real_total_integrand f) v0%:E).
Variables C D k : R.

(** Source for [aer_lemma_4_2]: OpenAI (2026), Lemma 4.2,
    blueprint ct:localization. The functional A integrates against
    the signed measure L' and tau is the controlling measure.
    Map their compact set of representatives into the covering
    space by j. The constant d is the convolution of the uniform
    part of the background. The function h gives the convolution
    of the projected contact measure at x. *)
Theorem aer_lemma_4_2 :
  0 <= C -> 0 < k ->
  exists c : R, 0 < c /\ forall (Y : metricType R) (j : Y -> X) (A : (Y -> R) -> R)
    (tau : set Y -> \bar R) (m : R),
    compact (@setT Y) -> continuous j -> @aer_contact_action R Y setT A m ->
    is_measure tau -> is_radon_measure tau ->
    (forall f : Y -> line, continuous f -> `|A f| <= C * radon_value tau (fun x => `|f x|)) ->
    forall r l t e d : R, 0 < r -> k*r <= l -> 1 <= t ->
    0 < e -> e <= 1 -> 0 < d ->
    radon_value tau (fun _ => 1) <= d*r^+n * E (D*t) ->
    forall w : X -> line, continuous w -> (forall x, 0 <= w x <= 1) ->
    (forall x z, w (x+v l z) = w x) ->
    (forall x y, `|w y-w x| <= mdist x y / r) ->
    forall x, let rho := c*e^+2*r/t^+2 in
      let g := fun s y => kernel l (x-j y,s) in
      let L := fun s => A (g s) in
      let V0 := fun s => radon_value tau (g s) + d in
      let f := fun s => A (fun y => w (j y)*g s y) - e*V0 s in
      (forall s, 0 < s -> s <= rho -> f s <= w x*L s - (e/2)*V0 s) /\
      forall (s : R) (h : R -> R), 0 < s -> s <= rho ->
        (forall u, s <= u <= rho -> 0 <= h u) ->
        0 <= f s - h s ->
        (forall u, s <= u <= rho -> exists z, 0 <= z /\
          int s u (fun a => a * (f a - h a)) z) ->
        [ /\ 0 < w x, h s + (e/2)*V0 s <= L s &
          forall u, s <= u <= rho -> exists z, 0 <= z /\
            int s u (fun a => a * (L a - (e/2)*V0 a)) z ].
Proof.
move=> cp kp.
pose H := fun y : X => kernel 1 (y,1).
have [c [cp' job]] := @aer_localisation_estimate R n C D k cp kp H
  (@aer_contact_gaussian_continuous R n 1 1 ltr01 ltr01)
  (fun u z => @aer_contact_gaussian_periodic R n 1 1 ltr01 ltr01 u z)
  (fun u => @aer_contact_gaussian_finite R n 1 u 1 ltr01 ltr01).
exists c; split=> // Y j A tau m cy cj act mt rt dom r l t e d rp kl t1 ep e1 dp
  budget w cw range per lip x rho g L V0 f.
have lp := lt_le_trans (mulr_gt0 kp rp) kl.
have gp s (sp : 0 < s) y := ltW (@aer_contact_gaussian_positive R n l y s lp sp).
have source s (sp : 0 < s) (sr : s <= rho) :
    f s <= w x*L s - (e/2)*V0 s.
  exact (job Y j A tau m cy cj act mt rt dom r l s t e d rp kl t1 ep e1 sp sr
    dp budget w (fun z => kernel l (z,s)) cw
    (@aer_contact_gaussian_continuous R n l s lp sp) range per lip (gp s sp)
    (fun z => @aer_contact_gaussian_finite R n l z s lp sp) x).
split; first exact source.
move=> s h sp sr hp sign area.
have [a [p [q [heat [_ [_ eqn]]]]]] := @aer_contact_periodised_heat R n s l sp lp.
have same y u (su : s <= u) : kernel l (y,u) = a (y,u).
  by rewrite /aer_contact_gaussian (eqn y u su).
have [w0 w1] := andP (range x).
apply: (@aer_localisation_convolution R n Y j cy cj A tau m act mt rt a (kernel l)
  x s rho (w x) e d f h sp sr w0 w1 ep dp
  (@aer_contact_heat_continuous R n s a p q heat) same _ _ sign area).
- move=> u it; split; first exact (hp u it).
  have up := lt_le_trans sp (andP it).1.
  exact (@aer_localisation_translate R n Y j tau cy cj mt rt
    (fun z => kernel l (z,u)) x (@aer_contact_gaussian_continuous R n l u lp up)
    (gp u up)).2.
move=> u /andP[su ur].
exact (source u (lt_le_trans sp su) ur).
Qed.
End Localisation.
