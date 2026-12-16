(** OpenAI (2026), Lemma 7.1. A minimal improvement of the previous graph *)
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
From Federer Require Import ComplexScalarCoordinateBounds ComplexModulus.
From OpenAI2026aer Require Import GluedMinimal FitSetup FitLocalImprovement FitHeightStep
  FitConstants FitWiener FitIteration FitRealIteration FitMetric FitVector FitGraphJets
  FitCellAddition FailureWindow FitAlgebra FitGraphDisplacement FitMeasure FitIntegratedSeries
  FitStepResidual FitStepSize FitFields FitGraphFlux FitCellSolution FitProjectedData
  FitMeasuredCorrection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitStepCorrection.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (a : X n) (U : set (X n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation horizontal := (fun z : X n => (p (z-a) : X m)).
Local Notation fn := (E m -> E l).
Variables (Q j J : nat).
Variable frame : mk2_8_2_projections T p q.
Local Notation ob := (@metric_open_ball R (X m)).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Local Notation coeff := ({ffun 'I_m -> int} -> ComplexScalars.C R).
Local Notation graph := ('I_l -> coeff).
Variable Z : @aer_fit_setup R m l Q j.
Local Notation box := (aer_fit_box_size Z).
Local Notation D := (aer_fit_period_size Z).
Local Notation rho := (D^-1).
Local Notation B := (aer_fit_band_price Z).
Local Notation K0 := (aer_fit_ring_bound Z).
Local Notation constant := (aer_fit_mass_floor Z).
Local Notation eps := (aer_fit_principal_limit Z).
Local Notation alpha := (aer_fit_slope_limit Z).
Local Notation limit := (aer_fit_step_limit Z).
Local Notation inner := ((D^+m)^-1*(constant/2)).
Local Notation A := (@aer_fit_cell_price R m l Q K0).
Local Notation beta := (@aer_fit_height_factor R j).
Local Notation update := (@aer_fit_improvement_cost R m l j B A inner eps alpha).
Local Notation inc := ( `|update.1*beta|).
Local Notation height := (D*(beta+ l%:R*inc)).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation pos := (fun z : L => pi (set_val z)).
Local Notation cuts := (aer_fit_band_family Z).
Local Notation bump := (aer_fit_outer_bump Z).
Local Notation c := (aer_fit_weight_square Z).
Local Notation T0 := (j%:Z).
Local Notation top := (T0+1).
Variables (C M r s : R).
Local Notation b0 := (fun e => M*(e/s)^+j.-1).
Local Notation matrix := ('I_m -> 'I_m -> coeff).
Local Notation system := (@aer_fit_system R m [the finType of 'I_l]).
Local Notation real := (@aer_fit_real_system R m 'I_l).
Local Notation grad := (@aer_fit_slope R m l).
Local Notation metric := (@aer_fit_metric R m l).
Local Notation vec := (@aer_fit_vector R m l).
Variables (ell : R) (y : E m).
Local Notation carrier := (@aer_failure_carrier R m l p q (p a+y) (q a) (120*ell) r).
Local Notation part := (pos @^-1` carrier).
Local Notation bundle := (measure_restrict V part).
Local Notation t := (D*ell).
Local Notation b := (b0 ell).
Local Notation amp := (beta*b).
Local Notation h0 := (fun x => (t^-1 *: (horizontal x-y) : X m)).
Local Notation h := (fun x : L => h0 (pos x)).
Local Notation scale := ((t^+m)^-1).
Local Notation emb := (ComplexScalars.embed R).
Local Notation mag := (@complex_modulus R).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation sub := (fun a0 a1 : coeff => fun k => a0 k-a1 k).
Local Notation action := (@aer_fit_measure_action R L bundle).
Local Notation integrated := (@aer_fit_integrated R m L action h).
Local Notation w := (fun x : L => scale*c (h x)).
Local Notation weight := (fun x : L => emb (w x)).
Variables (f : fn) (F : graph).
Local Notation old := (@aer_fit_displacement R n m p a y t l q (f y) (vec F)).
Local Notation v := (fun x : L => old (pos x)).
Local Notation corrected := (fun (P : graph) x =>
  f x+t *: (vec P (t^-1 *: (x-y)) : E l)).
Variables (Y : matrix) (fields : @aer_fit_fields R m l) (mass0 : R).
Local Notation u := (aer_fit_field_mass fields).
Local Notation H := (aer_fit_field_height fields).
Local Notation flux := (@aer_fit_graph_flux R m l F Y).
Local Notation output := (@aer_fit_step_output R m l p q a U V Q j Z M r s ell y).
Hypotheses (mp : 0 < M) (ep : 0 < ell) (es : ell <= s)
  (tol : aer_fit_setup_limits Z C M) (var : allard_local_varifold V)
  (repr : forall x, N m x <= box -> f (y+t *: x) = f y+t *: (vec F x : E l))
  (prior : system (top+2) F (alpha/2)) (rf : real F)
  (gf : metric (T0+2) (grad F) Y alpha)
  (old0 : minimal (ob 0 (128*rho)) (vec F))
  (total : bundle setT = mass0%:E)
  (src : integrated weight u)
  (first0 : forall i, integrated (fun x => weight x*emb (v x i)) (H i))
  (main : @aer_fit_projected_data R m l fields flux (grad F) Y (cuts 112%N) amp A)
  (lower : inner <= mag (mul (cuts 96%N) u 0)).


(** Source for [aer_fit_step_correction]: blueprint ce:fit
    and eq:ce:moment. Solve the projected equations
    at the current scale and return to the physical
    graph. The bounds for subsequent corrections
    contain only the relative height at this scale. *)
Theorem aer_fit_step_correction :
  exists P, [ /\ system (top+2) P (inc*b),
    minimal (ob y (88*ell)) (corrected P) & output (corrected P) ].
Proof.
have hm := measure_restrict_is_measure var.1 part.
have [ru rh] := @aer_fit_measured_reality R L m l bundle hm h w v u H src first0.
have [_ dp rp _ _] := aer_fit_setup_bounds Z.
have [_ _ range tiny fit] := @aer_fit_step_size R m l Q j Z C M s ell mp ep es tol.
have ap := ltW (@aer_fit_cell_price_positive R m l Q K0).
have [P [a0 [e0 [pc real0 mini gain [ac ec low inv]]]]] :=
  @aer_fit_cell_solution_step R m l T p q frame j rho cuts bump B A inner eps limit alpha
    (aer_fit_setup_order Z) rp (aer_fit_setup_family Z) (aer_fit_setup_parameters Z)
    Y F fields amp ap (aer_fit_setup_unit Z) range tiny fit prior rf gf old0 main lower ru rh.
have high : 0 <= top+2 by rewrite !addr_ge0.
have sub : 88*rho <= box.
  apply: le_trans _ (ltW (aer_fit_setup_wide Z)).
  by rewrite ler_pM2r // ler_nat.
have solved := @aer_fit_cell_update R m l T p q frame (top+2) (alpha/2) (update.1*amp)
  F P high prior pc f y D ell box dp ep repr 88 sub mini.
have res := @aer_fit_step_residual R m l p q a U V Q j Z M r s ell y
  f F P H u a0 e0 mass0 var ep repr total (aer_fit_mass_bound main) src first0
  pc real0 gain ac ec low inv.
have le := @aer_fit_increment_size R m l Q j Z M s ell mp ep es.
exists P; split.
- move=> i; exact (aer_fit_wiener_order (le_refl _) le (pc i)).
- exact solved.
exact res.
Qed.
End FitStepCorrection.
