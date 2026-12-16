(** OpenAI (2026), Lemma 7.1. A uniform upper mass bound at the fitting scale *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP HilbertFormCompactness.
From OpenAI2026aer Require Import DescentScale FailureTent.
From Federer Require Import TensorUP Hom Bilinear CoveringFamilyUP
  MetricSubsetBackground MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting ComparisonAdaptedProjections.
From OpenAI2026aer Require Import InitialCylinder.
From OpenAI2026aer Require Import FitFamily FitAcceptance InwardFailedEntries
  TypicalPoints.
From OpenAI2026aer Require Import GluedMinimal GluedJet GluedInitial.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP SummableRealFunctionUP HausdorffMeasure.
From Federer Require Import InnerNormInequalities TopologicalBorel.
From Allard Require Import AllardLocalWeightRegularity.
From OpenAI2026aer Require Import FailureWindow.
From Federer Require Import EuclideanBallVolume EuclideanRectangularAdjoint MetricClosedBalls.
From Allard Require Import AllardLocalIntegralDensity.
From MK2 Require Import DecayComparisonFrame.
From OpenAI2026aer Require Import ProjectionMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitCylinderMass.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (a : X n) (U : set (X n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation horizontal := (fun z : X n => (p (z-a) : X m)).
Local Notation vertical := (fun z : X n => (q (z-a) : X l)).

Variable frame : mk2_8_2_projections T p q.
Local Notation cyl := (@aer_cylinder R m l a p q).
Local Notation window y := (@aer_failure_window R m l p q (p a+y) (q a)).
Local Notation piece y := (@aer_failure_carrier R m l p q (p a+y) (q a)).
Variables (Q : nat) (M r s ell : R) (y : E m) (b : E l) (D : set (X n)).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pi (inc z)).
Local Notation bundle := (measure_restrict V (pos @^-1` D)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation B := (@metric_closed_ball R (X n)).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation origin := (j y+i b+a).
Local Notation start := (@aer_glued_cylinder R m l U V a Q p q M r).


(** Source for [aer_fit_mass_budget]: blueprint ce:fit.
    The ambient ball used for the upper mass estimate has
    radius 256 times the current radius. *)
Definition aer_fit_mass_budget := (Q%:R+1)*omega*2^+m*256^+m.
Local Notation budget := aer_fit_mass_budget.

(** Source for [aer_fit_mass_budget_positive]: blueprint ce:fit.
    The bound divided by the power of the radius is a
    positive constant. *)
Lemma aer_fit_mass_budget_positive : 0 < budget.
Proof.
have pos := (euclidean_unit_ball_volumeE R m).2.
have qp : 0 < (Q%:R:R)+1 by rewrite natr1 ltr0n.
have p2 : 0 < (2:R) by [].
have p256 : 0 < (256:R) by rewrite ltr0n.
exact (mulr_gt0 (mulr_gt0 (mulr_gt0 qp pos) (exprn_gt0 m p2))
  (exprn_gt0 m p256)).
Qed.

Hypotheses (ep : 0 < ell) (es : ell <= s) (rs : r = 512*s)
  (ys : N m y <= s) (bs : N l b <= s).

(** Source for [aer_fit_ambient_ball]: blueprint ce:fit.
    Use the centre of the old graph to apply the initial
    upper mass bound even at small radii. *)
Lemma aer_fit_ambient_ball :
  B a r origin /\
  forall x, N m (horizontal x-y) <= 120*ell ->
    N l (vertical x-b) <= 121*ell -> B origin (256*ell) x.
Proof.
have [_ [_ [_ [_ [pj [qi [pi0 [qj _]]]]]]]] := mk2_9_2_comparison_frame frame.
have split0 := mk2_8_2_projections_menne frame.
split.
- rewrite /metric_closed_ball /mkset (metric_sym a) inner_metric_distanceE.
  have le := @aer_horizontal_distance R m l a p q T split0 origin.
  rewrite addrK !(linD (hom_linear _)) pj pi0 qj qi addr0 add0r in le.
  rewrite addrK; apply: le_trans le _; apply: le_trans (lerD ys bs) _.
  rewrite rs -mulr2n -[s *+ 2]mulr_natl.
  by rewrite ler_pM2r ?ler_nat //; exact (lt_le_trans ep es).
move=> x bx vx.
rewrite /metric_closed_ball /mkset (metric_sym (origin:X n)) inner_metric_distanceE.
have le := @aer_horizontal_distance R m l origin p q T split0 x.
have eqn : x-origin = x-a-(j y+i b) by rewrite [j y+i b+a]addrC opprD addrA.
rewrite eqn !(linB (hom_linear _)) !(linD (hom_linear _)) pj pi0 qj qi addr0 add0r in le.
rewrite !(linB (hom_linear _)) in bx vx.
rewrite eqn; apply: le_trans le _; apply: le_trans (lerD bx vx) _.
by rewrite -mulrDl ler_pM2r // -natrD ler_nat.
Qed.

(** Source for [aer_fit_cylinder_mass]: blueprint ce:fit.
    The varifold may be restricted to the cylinder before
    projecting to the point. Only the support contributes. *)
Theorem aer_fit_cylinder_mass :
  allard_local_varifold V -> start ->
  (forall x, measure_support mu x -> D x ->
    N m (horizontal x-y) <= 120*ell /\ N l (vertical x-b) <= 121*ell) ->
  exists mass, bundle setT = mass%:E /\ 0 <= mass <= budget*ell^+m.
Proof.
move=> var [_ _ size _] bound.
have [center ball] := aer_fit_ambient_ball.
have room : 0 < 256*ell <= r.
  apply/andP; split; first by rewrite mulr_gt0 ?ltr0n.
  have lo : 0 <= (256:R) by rewrite ler0n.
  have hi : (256:R) <= 512 by rewrite ler_nat.
  rewrite rs; exact (ler_pM lo (ltW ep) hi es).
have mono := local_varifold_weight_is_measure var.
have cap : (mu D <= (budget*ell^+m)%:E)%E.
  have total := size _ _ center room.
  rewrite exprMn mulrA in total.
  rewrite (aer_weight_on_support var D).
  apply: le_trans _ total; apply: (measure_mono mono)=> x [sx dx].
  have [bx vx] := bound x sx.2 dx; exact (ball x bx vx).
have eqn : bundle setT = mu D by rewrite /measure_restrict setIT.
have pos0 := measure_nonnegative mono D.
rewrite eqn; case: (mu D) cap pos0=> [v| |] //.
by rewrite !lee_fin=> le ge; exists v; split=> //; apply/andP.
Qed.
End FitCylinderMass.
