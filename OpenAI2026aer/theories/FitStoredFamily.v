(** OpenAI (2026), Lemma 7.1. The family of admissible choices of graphs *)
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
From Federer Require Import ComplexScalarUP ComplexScalarSealed RealTrigonometryUP
  CircularTrigonometryUP CircularTrigonometrySealed.
From Allard Require Import AllardLocalFirstVariation.
From OpenAI2026aer Require Import DescentScale FitAcceptance GluedMinimal GluedJet
  GluedInitial FitPatchData FitOrders FitSetup FitLocalImprovement FitProjectedPair
  FitHeightStep FitConstants FitStoredPatch FitPairSystem FitPairAllowance FitStoredOverlap
  FitStoredBounds FitStoredInduction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitStoredFamily.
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
Local Notation fn := (E m -> E l).
Variables (Q j J : nat).
Variable frame : mk2_8_2_projections T p q.
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation ob := (@metric_open_ball R (X m)).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Local Notation orders := (@aer_fit_gain_order m j).
Variable Z : @aer_fit_setup R m l Q j.
Local Notation D := (aer_fit_period_size Z).
Local Notation B := (aer_fit_band_price Z).
Local Notation K0 := (aer_fit_ring_bound Z).
Local Notation constant := (aer_fit_mass_floor Z).
Local Notation eps := (aer_fit_principal_limit Z).
Local Notation alpha := (aer_fit_slope_limit Z).
Local Notation inner := ((D^+m)^-1*(constant/2)).
Local Notation A := (@aer_fit_cell_price R m l Q K0).
Local Notation beta := (@aer_fit_height_factor R j).
Local Notation update := (@aer_fit_improvement_cost R m l j B A inner eps alpha).
Local Notation sizes := (@aer_fit_pair_cost R m l eps orders B B A).
Local Notation reciprocal := (2*(2*B/inner)).
Local Notation inc := ( `|update.1*beta|).
Local Notation height := (D*(beta+ l%:R*inc)).
Local Notation gap := ( `|B*sizes.1.2*beta|).
Local Notation moment0 := ( `|2^+(m+2)*update.2*beta^+2|).
Local Notation k0 := ((m+2)+(m+2)).+1.
Variables (C M r s : R).
Local Notation start := (@aer_glued_cylinder R m l U V a Q p q M r).
Local Notation radius := (aer_scale_radius 2 s).
Local Notation mass := (@aer_fit_patch_mass R m l p q a U V Q r).
Local Notation data := (@aer_fit_patch_data R m l T p q a U V Q frame r s).
Local Notation stationary := (@allard_local_total_first_variation R n m U V U = 0%E).
Hypotheses (mp : 0 < M) (tol : aer_fit_setup_limits Z C M)
  (jk : (3 <= J)%N) (qp : (0 < Q)%N)
  (ou : open U) (var : allard_local_varifold V) (stat : stationary)
  (rs : r = 512*s) (initial : start).
Local Notation valid := (@aer_fit_stored_patch R m l T p q a U V Q j J frame Z C M r s).
Local Notation accept := (@aer_fit_accept R m l p q a U V r s (M/s^+j.-1) j).
Hypotheses (sp : 0 < s) (high : (J <= j.-1)%N).
Local Notation patch := (ob 0 (s/4)).
Local Notation cell d x := (patch `&` [set z | N m (z-x) < radius d/16]).
Local Notation region d x := (patch `&` [set z | N m (z-x) < radius d]).
Local Notation Y0 := (@aer_fit_pair_allowance R m j B moment0).
Local Notation K1 := (@aer_fit_pair_constant R m l j B alpha reciprocal gap Y0).
Local Notation charge := (D* l%:R*K1*(M/s^+j.-1)^+2).
Hypothesis cp : 0 < C.


(** Source for [aer_fit_stored_family]: blueprint ce:fit.
    The original jet bound and the comparison bound
    may depend on the initial radius. The constants
    for the two tests and for the height are uniform
    in that radius. *)
Theorem aer_fit_stored_family k :
  (k <= J)%N -> (forall y, N m y <= s -> mass s y M) ->
  exists (admissible : nat -> X m -> fn -> Prop) (C1 K2 : R),
    [ /\ 0 < C1, 0 < K2,
      (forall x, N m x <= s -> exists f, admissible 0%N x f),
      (forall d x f, N m x <= s -> admissible d x f -> accept d x f ->
        exists g, admissible d.+1 x g) &
      [ /\ (forall d x f, N m x <= s -> admissible d x f ->
              data (radius d) M C j J k0 x f),
        (forall x f, N m x <= s -> admissible 0%N x f -> jet patch f k s K2),
        (forall d x f, patch x -> admissible d x f -> minimal (cell d x) f) &
        forall d i x y f g, (i = d \/ i = d.+1) ->
          N m x <= s -> N m y <= s -> N m (x-y) <= radius d ->
          admissible d x f -> admissible i y g ->
          jet (region d x) (fun z => g z-f z) k (radius d)
            (C1*(radius d)^+(2*j-1)%N) ] ].
Proof.
move=> kj first0.
have [_ dp _ _ _] := aer_fit_setup_bounds Z.
have kn : 0 <= K1 by rewrite /aer_fit_pair_constant addr_ge0 ?normr_ge0.
have cn : 0 <= charge := mulr_ge0 (mulr_ge0 (mulr_ge0 (ltW dp) (ler0n R l)) kn)
  (sqr_ge0 _).
have idx := leq_trans kj (leq_trans high (leq_pred j)).
exists valid,(charge+1),(C*M*s); split.
- apply: le_lt_trans cn _; by rewrite ltrDl.
- exact (mulr_gt0 (mulr_gt0 cp mp) sp).
- move=> x xs.
  exact (@aer_fit_stored_start R m l T p q a U V Q j J frame Z C M r s
    mp tol jk qp ou var stat rs initial sp high x xs (first0 x xs)).
- exact (@aer_fit_stored_next R m l T p q a U V Q j J frame Z C M r s
    mp tol jk qp ou var stat rs initial sp high).
split.
- move=> d x f _ good; exact (aer_fit_stored_data good).
- move=> x f _ good.
  exact (@aer_fit_stored_initial R m l T p q a U V Q j J frame Z C M r s
    mp sp tol k x f kj good).
- move=> d x f _ good.
  exact (@aer_fit_stored_minimal R m l T p q a U V Q j J frame Z C M r s sp d x f good).
move=> d i x y f g adjacent _ _.
exact (@aer_fit_stored_overlap R m l T p q a U V Q j J frame Z C M r s
  mp sp cp tol jk var k idx d i x y f g adjacent).
Qed.
End FitStoredFamily.
