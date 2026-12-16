(** OpenAI (2026), Lemma 2.7. Sum the distribution bound for
    the distance to the initial configuration. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DescentMoment.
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
Hypotheses (mt : is_measure tau) (mn : is_measure nu)
  (large : 40 <= b) (sp : 0 < s) (dn : 0 <= d) (tp : 0 < t)
  (total : (tau (psi @` outer) <= (d*s^+m)%:E)%E)
  (small : h*b^+m+h < v) (choose : sel).
Hypotheses (mw : is_measure mu) (mp : (0 < m)%N) (mn0 : 0 <= M)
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
Local Notation W0 := (pow (H*(s*Num.sqrt d)) P).
Local Notation N := (M*b^+m*s^+m).
Local Notation f := (fun x : X => pow (dist l x) P).
Local Notation int a := (is_measure_integral (measure_restrict mu I) (real_total_integrand f) a%:E).

(** Source for [aer_descent_factor_nonnegative]: blueprint
    eq:lt:config-moment. *)
Lemma aer_descent_factor_nonnegative : 0 <= H.
Proof.
have b1 : 1 < b by apply: (lt_le_trans _ large); rewrite ltr1n.
have low := (andP (aer_scale_decay mp b1 ep em)).2.
have en := divr_ge0 (mulr_ge0 cn (ltW (lt_trans ltr01 b1))) (sqrtr_ge0 t).
by have [hn _ _] := aer_branch_constant_bounds low kn en.
Qed.

(** Source for [aer_descent_tail_power]: blueprint
    eq:lt:config-moment. Express the height distribution
    directly for the pth power of the distance. *)
Lemma aer_descent_tail_power i :
  0 < d -> (mu (I `&` [set x | (W0*A0^+i < f x)%R]) <= (N/2^+i)%:E)%E.
Proof.
move=> dp.
have [up du eq] := aer_level_fraction i dp.
have bd := aer_descent_tail mt mn large sp dn tp total small choose mw mp mn0 kn cn
  root ep eh em inj meas up du.
rewrite eq [M*b^+m / _ * _]mulrAC in bd.
apply: (le_trans _ bd).
apply: (measure_mono mw)=> x [ix hi]; split=> //.
rewrite /= ltNge; apply/negP=> near.
have zn : 0 <= dist l x by rewrite /aer_list_distance inner_norm_nonnegative.
have low := real_power_monotone zn near pp.
rewrite (aer_level_power P i aer_descent_factor_nonnegative sp dp ep eh) in low.
by move: hi; rewrite /= ltNge low.
Qed.

(** Source for [aer_descent_last_layer]: blueprint
    eq:lt:config-moment. Take a dyadic multiple of d reaching
    the threshold. No exceptional set is needed at this level. *)
Lemma aer_descent_last_layer :
  0 < d -> exists i, forall x, I x -> f x <= W0*A0^+i.
Proof.
move=> dp; have [i ti] := aer_level_terminal t dp.
have [up du eq] := aer_level_fraction i dp.
exists i=> x [sx [y iy px]].
have bound := aer_path_bound mt mn large sp dn tp total small choose
  sx iy px (ltW up) (or_introl ti) mp kn cn ep eh em du root.
have zn : 0 <= dist l x by rewrite /aer_list_distance inner_norm_nonnegative.
have hi := real_power_monotone zn bound pp.
by rewrite (aer_level_power P i aer_descent_factor_nonnegative sp dp ep eh) in hi.
Qed.

(** Source for [aer_descent_moment]: blueprint eq:lt:config-moment.
    The two terms are the mass of the patch times the first
    level and the geometric sum of the higher levels. *)
Theorem aer_descent_moment (a0 : R) :
  is_regular_measure mu -> measure_measurable mu I -> int a0 ->
  a0 <= W0*(M*s^+m) + W0*A0*N/(1-A0/2).
Proof.
move=> reg mi fi.
case: (eqVneq d 0)=> [eq|nz].
- have zero x (ix : I x) : f x <= 0.
    have hi := aer_descent_sup mt mn large sp dn tp total small choose
      mp kn cn dt root ep eh em (x:=x) ix.
    rewrite eq real_power_zero_base ?gt_eqF // mulr0 in hi.
    have zn : 0 <= dist l x by rewrite /aer_list_distance inner_norm_nonnegative.
    have ez : dist l x = 0 by apply/le_anti/andP; split.
    by rewrite /f ez real_power_zero_base ?gt_eqF.
  rewrite eq sqrtr0 !mulr0 real_power_zero_base ?gt_eqF // !mul0r add0r.
  exact (aer_restricted_minorant mw mi fi (real_total_zero_integral mw) zero (fun _ _ => lexx 0)).
have dp : 0 < d by rewrite lt_neqAle eq_sym nz.
have an : 0 <= A0 := real_power_nonnegative _ _.
have bn := le_trans (ler0n R 40) large.
have nn := mulr_ge0 (mulr_ge0 mn0 (exprn_ge0 m bn)) (exprn_ge0 m (ltW sp)).
exact (aer_layer_integral mw reg (real_power_nonnegative _ _) an (aer_layer_ratio_lt pp eh limit)
  nn (aer_descent_inner_mass sp mw root) (fun i => aer_descent_tail_power i dp)
  mi fi (aer_descent_last_layer dp)).
Qed.
End DescentMoment.
