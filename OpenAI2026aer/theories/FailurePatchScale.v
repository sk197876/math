(** OpenAI (2026), Lemma 7.2. Transport of all hypotheses on a failed fit. *)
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
From OpenAI2026aer Require Import TypicalPoints RealIntegrals FitPatchData FailureCylinder FailureTests
  FailureTestBounds FailureJet FailureMinimal.
From Allard Require Import AllardLocalVarifoldSimilarity AllardLocalIntegralDensity.
From Federer Require Import MeasureScaleIntegral MeasurePushforward SummableRealArithmetic.
From OpenAI2026aer Require Import GluedMinimal GluedJet GluedInitial.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP SummableRealFunctionUP HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailurePatchScale.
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
Local Notation fn := (E m -> E l).
Local Notation B y u := (@metric_open_ball R (X m) y u).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation ga := (scalar_absolute_value_norm R).
Local Notation scalar := (@aer_glued_jet R (E m) R^o (N m) abs (GN m) ga).
Local Notation HT := (@hausdorff_measure R (X m) m).
Local Notation int mu0 f I := (is_measure_integral mu0 (real_total_integrand f) I%:E).
Local Notation cylinder r := (@aer_cylinder R m l a p q r).
Local Notation cut r := (measure_restrict mu (cylinder r)).
Local Notation coord y ell z := (ell^-1 *: (horizontal z-y)).
Local Notation delta f z := (vertical z-f (horizontal z)).
Variables (c : R) (y : E m) (ell : R) (f : fn).
Hypothesis cp : 0 < c.
Local Notation F := (@allard_similarity R n c a).
Local Notation F0 := (@allard_similarity R m c 0).
Local Notation W0 := (@allard_similarity_inverse R n c a).
Local Notation mapped r := (@aer_cylinder R m l 0 p q (c* r)).
Local Notation Y := (c *: y).
Local Notation ell0 := (c* ell).
Local Notation g := (fun z => c *: f (c^-1 *: z)).
Local Notation top := (fun z : X n => p (z-0)).
Local Notation bottom := (fun z : X n => q (z-0)).
Local Notation base z := (ell0^-1 *: (top z-Y)).
Local Notation disp z := (bottom z-g (top z)).
Variables (O : set (X n)) (W : set (@metric_subset R GB (pi @^-1` O)) -> \bar R).
Local Notation nu := (@local_varifold_weight R n m O W).
Variables (Q : nat) (r : R).
Hypotheses (mm : is_measure mu) (scale : forall A, nu A = ((c^+m)%:E* mu (F @^-1` A))%E).
Local Notation scaled := (measure_restrict nu (mapped r)).
Variable frame : mk2_8_2_projections T p q.
Local Notation data := (@aer_fit_patch_data R m l T p q a U V Q frame).
Local Notation scaled_data := (@aer_fit_patch_data R m l T p q 0 O W Q frame).
Hypothesis support : forall z, measure_support nu (F z) <-> measure_support mu z.

(** Source for [aer_failure_dilated_ball]: blueprint
    eq:ce:physicalparameters. Identify the domains
    used in the two derivative estimates. *)
Lemma aer_failure_dilated_ball (d : R) :
  B Y (d* ell0) = [set z | B y (d* ell) (c^-1 *: z)].
Proof.
have eqn (z : E m) : Y-z = c *: (y-c^-1 *: z).
  by rewrite scalerBr scalerA mulfV ?(gt_eqF cp) // scale1r.
by apply/seteqP; split=> z; rewrite /metric_open_ball /=
  !inner_metric_distanceE eqn inner_normZ (gtr0_norm cp) mulrCA ltr_pM2l.
Qed.

(** Source for [aer_failure_patch_scale]: blueprint
    eq:ce:physicalparameters and eq:ce:moment. The ratio
    of the two fitting radii is unchanged. *)
Theorem aer_failure_patch_scale s M C j J k :
    data r s ell M C j J k y f ->
    scaled_data (c* r) (c* s) ell0 M C j J k Y g.
Proof.
move=> [smooth minimal low mass moment].
rewrite /aer_fit_patch_data /=.
have frac : ell0/(c* s) = ell/s by rewrite invfM mulrACA mulfV ?(gt_eqF cp) // mul1r.
rewrite frac aer_failure_dilated_ball.
split.
- rewrite [C* M*(c* s)]mulrCA.
  exact (@aer_failure_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)
    _ f J s (C* M* s) c cp smooth).
- exact (@aer_failure_minimal R m l T p q frame _ f c cp minimal).
- move=> z; rewrite -[z](@allard_similarity_inverseK R n c a cp).
  pose x := W0 z.
  move=> sz cz near.
  have sx := (support x).1 sz.
  have cx : cylinder r x by rewrite -(@aer_failure_cylinder R m l p q a c cp).
  have hit := (@aer_failure_base_ball R m l p a c y cp x (76* ell)).1.
  have hx : B y (76* ell) (horizontal x).
    apply: hit; by rewrite mulrCA.
  rewrite (@aer_failure_displacement R m l p q a c f cp)
    inner_normZ (gtr0_norm cp) [(_*_)*(c* ell)]mulrCA ler_pM2l //.
  exact (low _ sx cx hx).
- exact (@aer_failure_mass_estimate R m l p q a U V c y ell cp O W Q r mm scale _ mass).
exact (@aer_failure_centre_estimate R m l p q a U V c y ell f cp O W r mm scale _ _ moment).
Qed.

(** Source for [aer_failure_point_scale]: blueprint
    eq:ce:accept. The strict inequality witnessing
    failure is preserved. *)
Lemma aer_failure_point_scale z b :
    measure_support mu z -> cylinder r z -> B y (64* ell) (horizontal z) ->
    b* ell < N l (delta f z) ->
    [ /\ measure_support nu (F z), mapped r (F z),
      B Y (64* ell0) (top (F z)) &
      b* ell0 < N l (disp (F z)) ].
Proof.
move=> sz cz near off.
split; first exact ((support z).2 sz).
- by move: cz; rewrite -(@aer_failure_cylinder R m l p q a c cp).
- rewrite mulrCA; exact ((@aer_failure_base_ball R m l p a c y cp z _).2 near).
by rewrite (@aer_failure_displacement R m l p q a c f cp)
  inner_normZ (gtr0_norm cp) mulrCA ltr_pM2l.
Qed.
End FailurePatchScale.
