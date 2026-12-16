(** OpenAI (2026), Lemma 8.1. Changes of test function at the centres of the covering balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom Bilinear NormRegularity NormDifferentialUP
  NormClassOneUP NormCoordinateSystemUP.
From Federer Require Import NormDifferentialLinear NormRegularityOperations
  NormDifferentialChain NormDifferentialLocal NormDifferentialArithmetic
  NormClassOneLaws NormClassZeroComposition NormOpenDomainLaws.

From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric HilbertFormCompactness
  InnerNorm InnerNormInequalities InnerNormDifferential MetricClosedBalls
  EuclideanClosedBallCompact RealMetricBackground CompactSupportFunctionUP.
From OpenAI2026aer Require Import InwardAffine InwardSignedWeight ChartPullback.
From Federer Require Import CoveringFamilyUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardRecentre.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hA).
Local Notation NX := (inner_norm_real_norm hA).
Local Notation NY := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Local Notation cb := (@metric_closed_ball R X).
Local Notation ob := (@metric_open_ball R X).
Local Notation probe := (@compactly_supported_continuous_functions R X).
Variables (z : X) (P G : Hom E E) (l : R).
Hypotheses (change : @aer_inward_change R E N P G) (lp : 0 < l).
Local Notation T := (aer_inward_affine z P).
Local Notation U := (aer_inward_inverse z G).
Local Notation TK := (aer_inward_affineK z change).
Local Notation UK := (aer_inward_inverseK z change).
Local Notation D := (cb 0 (41* l/10)).
Local Notation B := (ob 0 (41* l/10)).
Local Notation Q := (ob z (5* l)).


(** Source for [aer_inward_affine_distances]: blueprint st:centre,
    eq:in:bulksigned. Translation drops out of both differences. *)
Lemma aer_inward_affine_distances (x y : X) :
  @mdist R X (T x) (T y) <= (6/5)*mdist x y /\
  @mdist R X (U x) (U y) <= (6/5)*mdist x y.
Proof.
rewrite !inner_metric_distanceE /aer_inward_affine /aer_inward_inverse.
split.
- rewrite opprD addrA (addrAC (P x) z) addrK -(linB (hom_linear P)).
  exact (aer_inward_stretch change _).
rewrite opprD addrA (addrAC (G x) (- G z)) addrK -(linB (hom_linear G)).
exact (aer_inward_inverse_stretch change _).
Qed.

(** Source for [aer_inward_affine_radii]: blueprint eq:in:bulksigned.
    Compare distances with the centre before and after the
    change of parameters. *)
Lemma aer_inward_affine_radii (x : X) :
  @mdist R X z (T x) <= (6/5)*@mdist R X 0 x /\
  @mdist R X 0 x <= (6/5)*@mdist R X z (T x).
Proof.
have eqn : T 0 = z by rewrite /aer_inward_affine (lin0 (hom_linear _)) add0r.
have left := (aer_inward_affine_distances 0 x).1.
have right := (aer_inward_affine_distances (T 0) (T x)).2.
by rewrite !TK eqn in right; rewrite eqn in left.
Qed.

(** Source for [aer_inward_affine_room]: blueprint eq:in:bulksigned.
    Use an open ball slightly larger than the fourfold closed
    ball in the new coordinates. Its closure maps strictly
    inside the scalar comparison patch. *)
Lemma aer_inward_affine_room :
  cb 0 (4* l) `<=` B /\ forall x, D x -> Q (T x).
Proof.
split=> x near.
- apply: (le_lt_trans near); move: lp; lra.
apply: (le_lt_trans (aer_inward_affine_radii x).1).
by have low : @mdist R X 0 x <= 41* l/10 := near; move: lp; lra.
Qed.

(** Source for [aer_inward_inverse_test]: blueprint eq:in:bulkvariation.
    Pull a compact test on the enlarged ball back to the
    original coordinates. *)
Theorem aer_inward_inverse_test (g : X -> R) :
  probe g -> real_function_support g `<=` B ->
  probe (fun x => g (U x)) /\ real_function_support (fun x => g (U x)) `<=` Q.
Proof.
move=> test sub.
pose f (x : X) := g (U x).
have support : real_function_support f `<=` cb z (123* l/25).
  apply: (@real_function_support_in_closed_set R X f _ (@metric_closed_ball_closed R X _ _)).
  move=> x out; apply: (@real_function_zero_off_support R X g (U x))=> hit; apply: out.
  have le : @mdist R X 0 (U x) < 41* l/10 := sub _ hit.
  have high := (aer_inward_affine_radii (U x)).1.
  rewrite UK in high; apply: (le_trans high); lra.
split; last by move=> x near; apply: (le_lt_trans (support _ near)); move: lp; lra.
split; last exact (subclosed_compact (@real_function_support_closed R X _)
  (@euclidean_closed_metric_ball_compact R m _ _) support).
have cu : continuous (fun x : X => (U x : X)).
  move=> x V0 near.
  have [r rp low] := (metricType_numDomainType.nbhs_mdistP (U x : X) _).1 near.
  apply: (proj2 (metricType_numDomainType.nbhs_mdistP x _)).
  exists (r/2); first exact (divr_gt0 rp (ltr0n R 2)).
  move=> y close; apply: (low (U y)); apply: (le_lt_trans (aer_inward_affine_distances x y).2).
  have {}rp : (0:R) < r by [].
  by have bound : mdist x y < r/2 := close; lra.
move=> x; exact (continuous_comp (cu x) (test.1 (U x))).
Qed.

(** Source for [aer_inward_centred_weight]: blueprint eq:in:bulksigned.
    The tent vanishes outside three quarters of its cell.
    Halving absorbs the distortion in the Lipschitz bound. *)
Theorem aer_inward_centred_weight (w : X -> R) :
  aer_inward_signed_weight z l w ->
  (forall x, 3* l/4 <= mdist z x -> w x = 0) ->
  aer_inward_signed_weight (0 : X) l (fun x => w (T x)/2).
Proof.
move=> weight off; constructor.
- move=> x; have /andP[lo hi] := aer_inward_signed_range weight (T x).
  apply/andP; split; lra.
- move=> x y; rewrite -mulrBl normrM normfV [ `|2|]ger0_norm ?ler0n // mulrAC.
  have le := le_trans (aer_inward_signed_lipschitz weight (T x) (T y))
    (aer_inward_affine_distances x y).1.
  by have := mdist_ge0 x y; lra.
move=> x far; rewrite off ?mul0r //.
by have := (aer_inward_affine_radii x).2; move: lp; lra.
Qed.

Variables (S W : set Y) (A K : set X) (phi : V -> E) (psi : E -> V).
Hypotheses (chart : is_norm_coordinate_system NY NX S W A phi psi 2%N)
  (ka : K `<=` A) (qk : Q `<=` K).
Local Notation base := (fun y => U (phi y)).
Local Notation map1 := (fun x => psi (T x)).
Local Notation back := (aer_chart_lift phi psi K).
Local Notation lift := (aer_chart_lift base map1 D).

(** Source for [aer_inward_affine_lift]: blueprint eq:in:bulksigned.
    The lifted tests agree on the whole ambient space. *)
Theorem aer_inward_affine_lift (g : X -> R) :
  (forall x, ~ D x -> g x = 0) -> lift g = back (fun x => g (U x)).
Proof.
move=> off; apply: funext=> y.
case: (pselect ((map1 @` D) y))=> on.
- have old : (psi @` K) y.
    move: on=> [x dx <-]; exists (T x)=> //.
    exact (@qk _ (aer_inward_affine_room.2 _ dx)).
  by rewrite (aer_chart_lift_on _ _ on) (aer_chart_lift_on _ _ old).
rewrite (aer_chart_lift_off _ _ on).
case: (pselect ((psi @` K) y))=> old; last by rewrite (aer_chart_lift_off _ _ old).
rewrite (aer_chart_lift_on _ _ old); move: old on=> [x kx <-] out.
rewrite (norm_coordinate_cancel chart (@ka _ kx)).
symmetry; apply: off=> hit; apply: out.
by exists (U x)=> //; rewrite UK.
Qed.

(** Source for [aer_inward_centred_lift]: blueprint eq:in:bulksigned.
    After the change of chart the only remaining factor in
    the ambient test is the scalar normalisation. *)
Lemma aer_inward_centred_lift (w : X -> R) :
  aer_inward_signed_weight z l w ->
  lift (fun x => w (T x)/2) = (fun y => back w y/2).
Proof.
move=> weight.
have off x : ~ D x -> w (T x)/2 = 0.
  move=> out; rewrite (aer_inward_signed_zero weight) ?mul0r //.
  rewrite leNgt; apply/negP=> near; apply: out.
  by apply: (le_trans (aer_inward_affine_radii x).2); move: lp; lra.
rewrite (aer_inward_affine_lift off).
by apply: funext=> y; rewrite /aer_chart_lift UK mulrA.
Qed.
End InwardRecentre.
