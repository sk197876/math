(** OpenAI (2026), Lemma 7.1. The properties retained at a fitting radius *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP HilbertFormCompactness.
From Federer Require Import TensorUP Hom Bilinear CoveringFamilyUP
  MetricSubsetBackground MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting ComparisonAdaptedProjections.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP SummableRealFunctionUP HausdorffMeasure.
From Federer Require Import TensorUP Hom EuclideanInnerProduct ComplexScalarUP
  ComplexScalarSealed RealTrigonometryUP CircularTrigonometryUP CircularTrigonometrySealed.
From OpenAI2026aer Require Import DescentScale InitialCylinder GluedJet FitPatchData
  FitHistory FitOrders FitRowEstimate FitCylinderMass FitSetup FitLocalImprovement
  FitProjectedPair FitHeightStep FitMassPrice FitMassAllowance FitIncrementBounds FitPairPatch.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitStoredPatch.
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
Variables (Q j J : nat).
Variable frame : mk2_8_2_projections T p q.
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation orders := (@aer_fit_gain_order m j).
Local Notation cap := (@aer_fit_mass_budget R m Q).
Variable Z : @aer_fit_setup R m l Q j.
Local Notation box := (aer_fit_box_size Z).
Local Notation D := (aer_fit_period_size Z).
Local Notation K := (aer_fit_scale_price Z).
Local Notation B := (aer_fit_band_price Z).
Local Notation K0 := (aer_fit_ring_bound Z).
Local Notation constant := (aer_fit_mass_floor Z).
Local Notation eps := (aer_fit_principal_limit Z).
Local Notation alpha := (aer_fit_slope_limit Z).
Local Notation inner := ((D^+m)^-1*(constant/2)).
Local Notation energy := (@aer_fit_energy_price R l K0 (m%:R*(m%:R*1))).
Local Notation A := (@aer_fit_cell_price R m l Q K0).
Local Notation beta := (@aer_fit_height_factor R j).
Local Notation update := (@aer_fit_improvement_cost R m l j B A inner eps alpha).
Local Notation sizes := (@aer_fit_pair_cost R m l eps orders B B A).
Local Notation reciprocal := (2*(2*B/inner)).
Local Notation inc := ( `|update.1*beta|).
Local Notation slope := (2*D* l%:R*inc).
Local Notation window := (2*K*inc).
Local Notation phase := (@aer_fit_mass_price R m cap slope beta energy).
Local Notation gap := ( `|B*sizes.1.2*beta|).
Local Notation moment0 := ( `|2^+(m+2)*update.2*beta^+2|).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation pos := (fun z : L => pi (set_val z)).
Local Notation base := (fun x : L => horizontal (pos x)).
Local Notation vert := (fun x : L => vertical (pos x)).
Local Notation cuts := (aer_fit_band_family Z).
Local Notation c := (aer_fit_weight_square Z).
Local Notation T0 := (j%:Z).
Local Notation top := (T0+1).
Local Notation k0 := ((m+2)+(m+2)).+1.
Variables (C M r s : R).
Local Notation cyl := (@aer_cylinder R m l a p q r).
Local Notation radius := (aer_scale_radius 2 s).
Local Notation allowance := (@aer_fit_mass_allowance R M s phase).
Local Notation mass := (@aer_fit_patch_mass R m l p q a U V Q r).
Local Notation data := (@aer_fit_patch_data R m l T p q a U V Q frame r s).
Local Notation ok := (@aer_fit_increment_bounds R m l (top+2) box K inc M s D J).
Local Notation ctl := (@aer_fit_scale_control R m l (top+2) box).
Local Notation core := [set x : L | N l (vert x) <= r].
Local Notation pair := (@aer_fit_pair_patch R L m V l base vert core D c
  (cuts 88%N) A sizes.1.1 reciprocal).
Local Notation b0 := (fun e => M*(e/s)^+j.-1).


(** Source for [aer_fit_stored_patch]: blueprint ce:fit and eq:ce:overlap.
    The public estimates suffice to charge a failed
    ball. For a further fitting step we also retain
    the mass estimate at half the radius and the
    bounds for the accumulated increments. Comparison
    with neighbouring balls uses the last moment
    estimate in the period coordinates. *)
Record aer_fit_stored_patch (d : nat) (y : E m) (f : fn) : Prop := {
  aer_fit_stored_data : data (radius d) M C j J k0 y f;
  aer_fit_stored_increments : ok d.+1 y f;
  aer_fit_stored_control : ctl y (D*radius d) f (window*M);
  aer_fit_stored_jet : jet setT f J s (slope*M*s);
  aer_fit_stored_mass : mass (radius d/2) y (allowance (radius d/2));
  aer_fit_stored_point : exists z,
    [ /\ measure_support mu z, cyl z & N m (horizontal z-y) < radius d ];
  aer_fit_stored_pair : pair (gap*b0 (radius d)) (moment0*(b0 (radius d))^+2)
    y (radius d) f
}.
End FitStoredPatch.
