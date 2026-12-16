(** OpenAI (2026), Lemma 7.1. Representation of the moment after solving the periodic equation *)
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
From OpenAI2026aer Require Import FitPatchData FitCutoffs FitOrders FitSetup
  FitLocalImprovement FitProjectedPair FitHeightStep FitConstants FitWiener FitIteration
  FitRealIteration FitVector FailureWindow FitCellGeometry FitConcentric FitAlgebra
  FitCharacter FitGraphDisplacement FitConjugate FitMeasure FitIntegratedSeries
  FitRingCorrection FitStepPrior FitCellResidual.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitStepResidual.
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
Local Notation vertical := (fun z : X n => (q (z-a) : X l)).
Local Notation fn := (E m -> E l).
Variables (Q j J : nat).
Variable frame : mk2_8_2_projections T p q.
Local Notation coeff := ({ffun 'I_m -> int} -> ComplexScalars.C R).
Local Notation graph := ('I_l -> coeff).
Local Notation orders := (@aer_fit_gain_order m j).
Local Notation d0 := (@aer_fit_cutoff_order m j).
Variable Z : @aer_fit_setup R m l Q j.
Local Notation box := (aer_fit_box_size Z).
Local Notation D := (aer_fit_period_size Z).
Local Notation rho := (D^-1).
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
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation pos := (fun z : L => pi (set_val z)).
Local Notation base := (fun x : L => horizontal (pos x)).
Local Notation vert := (fun x : L => vertical (pos x)).
Local Notation cuts := (aer_fit_band_family Z).
Local Notation bump := (aer_fit_outer_bump Z).
Local Notation chi := (aer_fit_root_weight Z).
Local Notation c := (aer_fit_weight_square Z).
Local Notation dc := (aer_fit_weight_gradient Z).
Local Notation T0 := (j%:Z).
Local Notation top := (T0+1).
Variables (C M r s : R).
Local Notation mass := (@aer_fit_patch_mass R m l p q a U V Q r).
Local Notation b0 := (fun e => M*(e/s)^+j.-1).
Local Notation q0 := ((m+2)%:Z).
Local Notation system := (@aer_fit_system R m [the finType of 'I_l]).
Local Notation real := (@aer_fit_real_system R m 'I_l).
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
Local Notation z := (cuts 88%N).
Local Notation emb := (ComplexScalars.embed R).
Local Notation re := (@ComplexScalars.re R).
Local Notation val0 := (@aer_fit_function R m).
Local Notation W := (@aer_fit_wiener R m).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation sub := (fun a0 a1 : coeff => fun k => a0 k-a1 k).
Local Notation action := (@aer_fit_measure_action R L bundle).
Local Notation integrated := (@aer_fit_integrated R m L action h).
Local Notation w := (fun x : L => scale*c (h x)).
Local Notation weight := (fun x : L => emb (w x)).
Local Notation diff := (fun (g : fn) x => (t^-1 *: (vert x-g (base x)) : E l)).
Local Notation height0 := (fun (g : fn) i => fun x : L =>
  emb (scale*re (val0 z (h x))*diff g x i)).
Local Notation room := (128*rho < @CircularTrigonometry.half_period R).


(** Source for [aer_fit_step_output]: blueprint eq:ce:moment.
    The mass and the reciprocal of its local comparison
    function are kept together with the moment of the
    corrected graph. *)
Definition aer_fit_step_output (g : fn) :=
  exists (mass0 : R) (u a0 e0 : coeff) (R0 : graph), [ /\ bundle setT = mass0%:E,
    W (-q0) u A, integrated weight u, W q0 a0 sizes.1.1 &
    [ /\ W q0 e0 reciprocal, mul z (mul a0 e0) = z,
      W (-q0) (mul z (sub u a0)) (B*sizes.1.2*amp),
      (forall i, integrated (height0 g i) (R0 i)) &
      forall i, W (-q0) (R0 i) (update.2*amp^+2) ] ].

(** Source for [aer_fit_step_band]: blueprint eq:ce:moment.
    The Fourier order for a measured field is lower
    than the order chosen for the cutoffs. *)
Lemma aer_fit_step_band :
  W q0 z B /\ @aer_fit_conjugate R m z = z.
Proof.
have [_ _ high [under _]] := @aer_fit_cell_indices R m l Q j Z.
have band := @aer_fit_cutoff_band R m d0 rho cuts bump B (aer_fit_setup_family Z) 88%N isT.
exact (conj (aer_fit_wiener_order (le_trans under high) (le_refl _)
  (aer_fit_band_bound band)) (aer_fit_band_real band)).
Qed.

Variables (f : fn) (F : graph).
Local Notation old := (@aer_fit_displacement R n m p a y t l q (f y) (vec F)).
Local Notation v := (fun x : L => old (pos x)).
Local Notation corrected := (fun (P : graph) x =>
  f x+t *: (vec P (t^-1 *: (x-y)) : E l)).
Variables (P H : graph) (u a0 e0 : coeff) (mass0 : R).
Local Notation residual := (fun i => mul z (sub (H i) (mul (P i) u))).
Hypotheses (var : allard_local_varifold V) (ep : 0 < ell)
  (repr : forall x, N m x <= box -> f (y+t *: x) = f y+t *: (vec F x : E l))
  (total : bundle setT = mass0%:E) (uc : W (-q0) u A)
  (src : integrated weight u)
  (first0 : forall i, integrated (fun x => weight x*emb (v x i)) (H i))
  (pc : system (top+2) P (update.1*amp)) (rp : real P)
  (gain : forall i, W (-q0) (residual i) (update.2*amp^+2))
  (ac : W top a0 sizes.1.1) (ec : W top e0 reciprocal)
  (low : W (-q0) (mul z (sub u a0)) (B*sizes.1.2*amp))
  (inv : mul z (mul a0 e0) = z).

(** Source for [aer_fit_step_residual]: blueprint eq:ce:moment.
    The mass and height measurements refer to the
    same restriction. On this restriction the local
    periodic representative gives the original graph. *)
Theorem aer_fit_step_residual : aer_fit_step_output (corrected P).
Proof.
have [_ dp radial _ _] := aer_fit_setup_bounds Z.
have [_ _ _ [under _]] := @aer_fit_cell_indices R m l Q j Z.
have below : q0 <= top+2 by apply: le_trans under _; rewrite lerDl.
have inside x (dx : carrier x) : N m (h0 x) <= box.
  have loc := @aer_fit_cell_location R m l p q a r ell D y ep dp x dx.
  exact (le_trans (ltW loc.2) (ltW (aer_fit_setup_wide Z))).
have space : room.
  apply: le_lt_trans _ (aer_fit_setup_room Z).
  have positive := mulr_gt0 (ltac:(by rewrite ltr0n) : (0:R) < 128) radial.
  by rewrite -[leLHS]mul1r ler_pM2r // ler1n.
have plateau := @aer_fit_ring_correction R m d0 rho radial cuts bump B
  (aer_fit_setup_family Z) chi c dc K0 (aer_fit_setup_ring Z) space scale.
have [zc rz] := aer_fit_step_band.
have moment := @aer_fit_cell_residual R m l p q a U V ell y D c z B f F P H u
  (update.1*amp) box carrier var dp ep inside repr zc rz plateau
  (fun i => aer_fit_wiener_order below (le_refl _) (pc i)) rp src first0.
exists mass0,u,a0,e0,residual; split.
- exact total.
- exact uc.
- exact src.
- exact (aer_fit_wiener_order under (le_refl _) ac).
split.
- exact (aer_fit_wiener_order under (le_refl _) ec).
- exact inv.
- exact low.
- exact moment.
exact gain.
Qed.
End FitStepResidual.
