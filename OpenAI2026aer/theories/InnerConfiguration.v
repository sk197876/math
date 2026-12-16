(** OpenAI (2026), Proposition 8.4, blueprint in:finish.
    The two estimates on the inner ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricSubsetBackground HausdorffMeasure PositiveMetricDensityCarrier
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureSupport
  MetricDensities PartialFunctionUP Hom InnerNorm NormDifferentialUP NormClassOneUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardLocalIntegralDensity.
From OpenAI2026aer Require Import ProjectionMass ConfigurationCover.
From Federer Require Import RealPower MeasureIntegralUP SummableRealFunctionUP
  MeasureDensity MeasurePushforward BorelRegularMeasureUP RadonBorelRegularity
  RadonMeasureUP TopologicalBorel.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TubeTilt ReferenceWeight NearestTube BaseDistance
  InnerTube SelectedMass InfluenceMass WeightedImage TubeSelectedEnergy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InnerConfiguration.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation G := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R G (pt @^-1` U)).
Local Notation pos := (fun z : L => pt (set_val z)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Variables (S K W : set X) (k : R) (s rho : X -> R) (u : X -> E).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation base := (fun z : L => P (pos z)).
Local Notation len := (fun z : L => N (pos z-P (pos z))).
Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (dist : @aer_base_distance R n U m S W s rho u).
Variable F : E -> Hom E E.
Hypotheses (dp : is_norm_class_one_field N N U P F)
  (integral : is_local_integral_varifold V)
  (stationary : variation U = 0%E)
  (proper : @aer_proper_on_support R n m U V P S)
  (ck : compact K) (ks : K `<=` S).
Local Notation var := (integral.1).
Variables (Xi : E -> Hom E (Hom E E)) (D : E -> Hom E E).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation nu := (measure_pushforward P mu).
Local Notation proj f := (measure_pushforward base (measure_with_density V (real_total_integrand f))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation weight := (@aer_tube_weight R n m S U Xi D true).
Local Notation total Z := (proj tilt Z + proj weight Z)%E.
Local Notation ball r := [set y : X | s y < r^+2].
Local Notation disk r := (base @^-1` (ball r)).
Local Notation big r := (S `&` ball (3*r/4)).
Local Notation energy := (aer_unweighted_energy V s tube Xi D).
Local Notation second r B := (is_measure_integral (measure_restrict V (disk (3*r/4)))
  (real_total_integrand (fun z => (len z)^+2)) B%:E).

(** Source for [aer_inner_second_moment]: blueprint in:finish,
    eq:in:selectedenergy. Drop the nonnegative projected terms. *)
Lemma aer_inner_second_moment (r H0 L0 : R) :
  energy r H0 L0 -> exists B, second r B /\ B <= L0*H0*r^+m.
Proof.
move=> raw; destruct raw as [B [T1 [G0 [ib it ig sum]]]].
have mt := @aer_weighted_image_measure R L X V var.1 base tilt
  (aer_tube_tilt_nonnegative tube).
have mg := @aer_weighted_image_measure R L X V var.1 base weight
  (@aer_tube_weight_nonnegative R n m S U Xi D true).
have tp : 0 <= T1.
  by have h := measure_nonnegative mt (big r); rewrite it lee_fin in h.
have gp : 0 <= G0.
  by have h := measure_nonnegative mg (big r); rewrite ig lee_fin in h.
exists B; split=> //.
exact (le_trans (ler_wpDr (mulr_ge0 (sqr_ge0 _) (addr_ge0 tp gp)) (lexx _)) sum).
Qed.

Variables (b Q : nat) (qp : (0 < Q)%N) (region : set X) (l beta : R).
Local Notation small r := ((S `&` ball (l*r)) `&` region).
Local Notation covers r H0 d M := (aer_configuration_cover V P F K b qp
  (S `&` ball (l*r)) (big r) d M beta H0 r).
Local Notation excess := (fun r C : R => (nu (small r) <= (Q%:R:R)%:E*Ha (small r) +
  C%:E*total (big r))%E).
Local Notation inner := (aer_inner_bounds V S s region Q l beta).

(** Source for [aer_inner_configuration]: blueprint in:finish,
    eq:in:highermoment and eq:in:influencemass. Apply the estimates
    from Lemmas 2.5 and 2.7 with constants independent of r. *)
Theorem aer_inner_configuration (d M L0 C0 : R) :
  0 < l <= 3/4 -> 2 < beta -> 0 < d -> 0 <= M -> 0 <= L0 -> 0 <= C0 ->
  exists C : R, 0 < C /\
    forall r H0, 0 < r -> 0 < H0 -> energy r H0 L0 ->
    covers r H0 d M -> excess r C0 -> inner r H0 C.
Proof.
move=> /andP[lp lu] bp d0 m0 l0 cp.
have [A [ap moment]] := aer_configuration_higher_moment (aer_tube_open tube)
  integral stationary dp proper ck ks b qp d0 m0 bp l0.
exists (A+C0*L0); split; first by rewrite ltr_wpDr ?mulr_ge0.
move=> r H0 rp hp en cover mass.
have [B [ib bound]] := aer_inner_second_moment en.
have md t : measure_measurable V (disk t).
  exact (borel_regular_borel_measurable var.1 (radon_borel_regular var.1 var.2)
    (open_borel_set (aer_inner_tube_open tube dist dp t))).
have on_base t : base @^-1` (S `&` ball t) = disk t.
  apply/seteqP; split=> z; first by case.
  by move=> hz; split=> //; exact (aer_tube_range tube (set_valP z)).
have sub : S `&` ball (l*r) `<=` big r.
  have le : l*r <= 3*r/4 by rewrite mulrAC; exact (ler_wpM2r (ltW rp) lu).
  have p0 := mulr_ge0 (ltW lp) (ltW rp).
  move=> y [sy hy]; split=> //; exact (lt_le_trans hy (lerXn2r 2 p0 (le_trans p0 le) le)).
split.
- move=> G0 ig.
  have step := @moment _ _ H0 r B G0 sub.
  rewrite !on_base in step.
  have hi := step (md _) (md _) hp rp cover ib bound ig.
  exact (le_trans hi (ler_wpM2r (ltW (exprn_gt0 m rp))
    (ler_wpM2r (real_power_nonnegative _ _) (ler_wpDr (mulr_ge0 cp l0) (lexx _))))).
have hi := aer_selected_scalar_mass var rp cp en mass.
apply: (le_trans hi (leeD (lexx _) _)); rewrite lee_fin.
have p0 : 0 <= H0/r^+2 by rewrite divr_ge0 ?sqr_ge0 ?ltW.
exact (ler_wpM2r (ltW (exprn_gt0 m rp)) (ler_wpM2r p0 (ler_wpDl (ltW ap) (lexx _)))).
Qed.

End InnerConfiguration.
