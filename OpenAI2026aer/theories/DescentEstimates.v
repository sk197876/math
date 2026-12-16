(** OpenAI (2026), Lemma 2.7. The normalised moment
    of the root configuration on the inner half ball. *)
From mathcomp Require Import all_boot all_fingroup all_order all_algebra finmap
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import NonnegativeSum NonnegativeSumSupport NonnegativeSumCountable.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness MetricDensities MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From OpenAI2026aer Require Import DensityCount FibreEntries.

From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureFiniteUnionBound.
From OpenAI2026aer Require Import DensityEntries ListMatching FibrePermutation ConfigurationFibre.

From Federer Require Import RealPower HausdorffMeasure MeasurePushforward MeasureSupport
  CoveringFamilyUP MetricClosedBalls InnerNormInequalities.
From OpenAI2026aer Require Import NormalList DescentScale DescentGeometry DescentBranch
  DescentLevel DescentCover DescentEnergy DescentPatch DescentPath.

From Federer Require Import MeasureIntegralUP MeasureRestriction SummableRealFunctionUP
  RegularMeasureUP LatticeL1ApproximationLaws RealPowerContinuity.
From OpenAI2026aer Require Import DescentTail DescentExponent DescentLayers HeightLower.

From Federer Require Import TopologicalBorel BorelFunctionUP BorelFunctionBasic BorelContinuousRegion
  BorelRegularMeasureUP BorelFamilyBasic MeasureAlmostUP MeasureAlmostBasic.
From Allard Require Import AllardLocalWeightRegularity.
From OpenAI2026aer Require Import DescentRoot DescentMoment ProjectionMass
  IntegralCauchy ListContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DescentEstimates.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Variables (p : X -> X) (D : X -> Hom E E).
Local Notation count := (@aer_density_count R n m U V p D).
Variables (j q : nat) (g : X -> R_n R j).
Local Notation listQ := ('I_q -> R_n R j)%type.
Variables (qp : (0 < q)%N) (psi : inner_metric_space (@euclidean_inner_productP R m) -> X).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation B := (@metric_open_ball R Y).
Local Notation patch y r := (psi @` (B y r)).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation mh := (@hausdorff_measure_is_measure R X m).
Local Notation nu := (measure_pushforward p mu).
Local Notation supp := (U `&` measure_support mu).
Local Notation good := (aer_matching_fibre V p D g).
Local Notation wrong := [set x | count x <> (q%:R)%:E].
Local Notation dist u x := (aer_list_distance qp u (g x)).
Variables (v h M K C0 : R).
Local Notation width r e := (K*r*Num.sqrt e).
Variable tau : set X -> \bar R.
Variables (a : Y) (b s d t : R).
Local Notation cfg := (aer_patch_configuration V p D g qp psi v h M K C0).
Local Notation sel := (aer_patch_selection V p D g qp psi v h M K C0 tau a b s t).
Local Notation outer := (B a (4*s)).
Local Notation inner := (B a (s/2)).
Local Notation r := (aer_scale_radius b s).
Local Notation budget := (aer_scale_budget m b d).
Local Notation cross := (aer_energy_crossings psi tau nu a b s M).
Hypotheses (mt : is_measure tau) (var : allard_local_varifold V)
  (large : 40 <= b) (sp : 0 < s) (dn : 0 <= d) (tp : 0 < t)
  (total : (tau (psi @` outer) <= (d*s^+m)%:E)%E)
  (small : h*b^+m+h < v) (choose : sel).
Hypotheses (mp : (0 < m)%N) (mn0 : 0 <= M)
  (kn : 0 <= K) (cn : 0 <= C0) (dt : d <= t).
Variable l : listQ.
Hypothesis root : cfg a s d l.
Variable beta : R.
Hypotheses (ep : 0 < beta) (eh : beta < 1/2) (em : m%:R*beta < 1).
Local Notation H := (aer_branch_constant (aer_scale_ratio m b beta) K (C0*b/Num.sqrt t)).
Local Notation I := (supp `&` (p @^-1` (psi @` inner))).
Local Notation pow := (@real_power R).
Hypotheses (inj : forall x y, outer x -> outer y -> psi x = psi y -> x = y)
  (meas : forall y r, B y r `<=` outer -> measure_measurable tau (patch y r)).
Variable P : R.
Hypotheses (pp : 0 < P) (limit : (1/2-beta) * P < 1).
Local Notation A0 := (aer_layer_ratio P beta).
Local Notation J := (inner_metric_space (@euclidean_inner_productP R j)).
Local Notation region := (p @^-1` (psi @` inner)).
Local Notation f := (fun x : X => pow (dist l x) P).
Hypotheses (ou : open U) (bi : borel_set (psi @` inner : set X))
  (cp : forall x, U x -> {for x, continuous p})
  (cg : forall x, U x -> {for x, continuous (g : X -> J)}).

(** Source for [aer_inner_borel]: blueprint eq:lt:config-moment.
    The projection only needs to be continuous on the tube. *)
Lemma aer_inner_borel : borel_set I.
Proof.
have bs := borel_family_binary_intersection (borel_sets_family X)
  (open_borel_set ou) (closed_borel_set (@measure_support_closed R X mu)).
pose p0 (x : X) := if pselect (U x) then p x else (0 : X).
have bp : is_borel_function p0 :=
  @borel_continuous_region_extension X X U p 0 (open_borel_set ou) cp.
have eqn : I = supp `&` (p0 @^-1` (psi @` inner)).
  apply/seteqP; split=> x [[ux sx] hx]; split; try by split.
  - have h0 : p0 x = p x by rewrite /p0; case: (pselect (U x)).
    by change ((psi @` inner) (p0 x)); rewrite h0.
  have h0 : p0 x = p x by rewrite /p0; case: (pselect (U x)).
  by change ((psi @` inner) (p0 x)) in hx; rewrite h0 in hx.
rewrite eqn.
exact (borel_family_binary_intersection (borel_sets_family X) bs (borel_function_preimage bp bi)).
Qed.

(** Source for [aer_inner_restriction]: blueprint eq:lt:config-moment.
    The restriction to the relative support is immaterial for
    the integral with respect to the spatial weight. *)
Lemma aer_inner_restriction :
  measure_restrict mu region = measure_restrict mu I.
Proof.
apply: funext=> A; rewrite /measure_restrict (aer_weight_on_support var (region `&` A)).
by rewrite setIA.
Qed.

(** Source for [aer_descent_estimates]: blueprint eq:lt:config-moment.
    The integral exists. Take the positive pth root after
    dividing by the mth power of the outer radius. *)
Theorem aer_descent_estimates :
  exists w : R, [ /\ is_measure_integral (measure_restrict mu region)
      (real_total_integrand f) w%:E, 0 <= w &
    pow ((s^+m)^-1*w) P^-1 <= pow (aer_moment_factor m M b A0) P^-1 * H*s*Num.sqrt d ].
Proof.
have mw := allard_local_weight_is_measure var.
have mn := measure_pushforward_is_measure p mw.
have br := allard_local_weight_borel_regular ou var.
have reg := borel_regular_is_regular mw br.
have mi := borel_regular_borel_measurable mw br aer_inner_borel.
have finite := le_lt_trans (aer_descent_inner_mass sp mw root) (ltry _).
have gc x (ix : I x) := @cg x ix.1.1.
have high x (ix : I x) := aer_descent_sup mt mn large sp dn tp total small choose
  mp kn cn dt root ep eh em ix.
have [w wi] := aer_list_moment_exists mw br aer_inner_borel finite gc pp high.
have mm := measure_restrict_is_measure mw I.
have wn : 0 <= w.
  apply: (aer_real_integral_nonnegative mm wi).
  apply: (measure_almost_everywhere_mono mm _ (measure_almost_everywhere_true mm))=> x _.
  exact (real_power_nonnegative (dist l x) P).
have bound := aer_descent_moment mt mn large sp dn tp total small choose mw mp mn0 kn cn dt
  root ep eh em inj meas pp limit reg mi wi.
have bn := le_trans (ler0n R 40) large.
have hn := aer_descent_factor_nonnegative t large mp kn cn ep em.
have an : 0 <= A0 := real_power_nonnegative _ _.
exists w; rewrite aer_inner_restriction; split=> //.
exact (aer_descent_root mn0 bn sp hn an (aer_layer_ratio_lt pp eh limit) pp wn bound).
Qed.
End DescentEstimates.
