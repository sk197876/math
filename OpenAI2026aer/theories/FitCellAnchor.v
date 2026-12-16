(** OpenAI (2026), Lemma 7.1. The mass anchor in the period coordinates *)
From mathcomp Require Import all_boot all_order all_algebra finmap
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
From Federer Require Import MeasureIntegralUniqueness.
From OpenAI2026aer Require Import FitPatchData.
From Federer Require Import TensorUP Hom.
From OpenAI2026aer Require Import FitBundleIntegral FitMassSuccessor.
From Federer Require Import MeasureAlmostUP MeasureAlmostBasic ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus.
From OpenAI2026aer Require Import FitCharacter FitWiener FitAlgebra FitMeasure FitIntegratedSeries
  FitEnergyCarrier FitAnchorIntegral FitPositiveTest.
From OpenAI2026aer Require Import FitAnchorBundle FitCellScale FitRingSquare FitConcentric
  FitCutoffs FitMassPhysical.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitCellAnchor.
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
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation ga := (scalar_absolute_value_norm R).
Local Notation scalar := (@aer_glued_jet R (E m) R^o (N m) abs (GN m) ga).
Local Notation HT := (@hausdorff_measure R (X m) m).
Local Notation coeff := ({ffun 'I_m -> int} -> ComplexScalars.C R).
Local Notation int mu0 f I := (is_measure_integral mu0 (real_total_integrand f) I%:E).
Local Notation cylinder r := (@aer_cylinder R m l a p q r).
Local Notation cut r := (measure_restrict mu (cylinder r)).
Local Notation coord y ell z := (ell^-1 *: (horizontal z-y)).
Local Notation delta f z := (vertical z-f (horizontal z)).
Variable Q : nat.

Variables (r ell : R) (y : E m).
Local Notation mass := (@aer_fit_patch_mass R m l p q a U V Q r).
Local Notation test := (@aer_fit_test R m 1%N).
Local Notation half := (1/2:R).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pi (inc z)).
Variable D : set (X n).
Local Notation bundle := (measure_restrict V (pos @^-1` D)).
Local Notation h2 := (fun z => coord y (ell/2) z).
Hypotheses (var : allard_local_varifold V) (dw : D `<=` cylinder r)
  (md : measure_measurable mu D) (mw : measure_measurable mu (cylinder r))
  (off : forall z, cylinder r z -> ~ D z -> 74 <= N m (coord y ell z)).
Variables (c delta : R) (u : E m -> R) (I0 : R).
Local Notation carrier := [set x : L | measure_support mu (pos x) /\ D (pos x)].
Local Notation f := (fun x : L => u (coord y ell (pos x))).
Hypotheses (qp : (0 < Q)%N) (ep : 0 < ell) (dc : delta <= c/2)
  (test0 : @aer_fit_positive_test R m c u)
  (prior : mass ell y delta) (iv : int bundle (fun x => u (half*:h2 (pos x))) I0).

Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation mag := (@complex_modulus R).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation ev := (@aer_fit_function R m).
Local Notation W := (@aer_fit_wiener R m).
Local Notation action := (@aer_fit_measure_action R L bundle).
Variables (T0 : R) (n0 : nat) (cuts : nat -> coeff) (bump : coeff) (B : R)
  (chi c0 : E m -> R) (dc0 : E m -> Hom (E m) R^o) (K0 : R).
Local Notation rho := (T0^-1).
Local Notation t := (T0*ell).
Local Notation scale := ((t^+m)^-1).
Local Notation lower := ((T0^+m)^-1*(c/2)).
Local Notation h := (fun x : L => coord y t (pos x)).
Local Notation w := (fun x : L => scale*c0 (h x)).
Local Notation integrated := (@aer_fit_integrated R m L action h).
Local Notation z := (cuts 96%N).
Variable A : coeff.
Hypotheses (tp : 0 < T0) (order : (m+2 <= n0)%N)
  (family : @aer_fit_cutoffs R m n0 rho cuts bump B)
  (wt : @aer_fit_ring_test R m rho chi c0 dc0 K0)
  (source : integrated (fun x => emb (w x)) A).


(** Source for [aer_fit_cell_anchor]: blueprint eq:ce:moment.
    The fixed positive test at unit radius is used twice.
    It gives a point for the comparison of the two graph
    heights and a lower bound for the constant Fourier
    mode of the localised mass. *)
Theorem aer_fit_cell_anchor :
  (exists x, [ /\ measure_support mu x, cylinder r x & N m (horizontal x-y) < ell ]) /\
  lower <= mag (mul z A 0).
Proof.
have same : (fun x => u (half*:h2 (pos x))) = f.
  by apply: funext=> x; rewrite (@aer_fit_half_coordinate R m l p a ell y (pos x)).
have local : int bundle f I0 by rewrite -same.
split.
- have [x [sx dx near]] := @aer_fit_anchor_support R m l p q a U V Q r ell y D
    var dw md mw off c delta u I0 qp ep dc test0 prior local.
  by exists x; split=> //; exact (@dw x dx).
have total : scale*(c/2*ell^+m) = lower.
  rewrite (exprMn m T0) invfM.
  transitivity (lower*((ell^+m)^-1*ell^+m)); first ring.
  by rewrite mulVf ?(gt_eqF (exprn_gt0 m ep)) // mulr1.
have sp : 0 <= scale by rewrite invr_ge0 exprn_ge0 ?mulr_ge0 ?ltW.
have band := @aer_fit_cutoff_band R m n0 rho cuts bump B family 96%N isT.
have idx : (m+2)%:Z <= n0%:Z by rewrite lez_nat.
have zc := aer_fit_wiener_order idx (le_refl _) (aer_fit_band_bound band).
have nonneg x (_ : carrier x) : 0 <= w x.
  by rewrite (aer_fit_ring_square wt _) mulr_ge0 // sqr_ge0.
rewrite -total.
apply: (@aer_fit_anchor_frequency R m l p q a U V Q r ell y D var dw md mw off
  c delta u I0 qp ep dc test0 prior local h w A z B scale sp source zc
  (aer_fit_band_positive band) nonneg)=> x cx hit.
have point : N m (horizontal (pos x)-y) < ell.
  by rewrite (@aer_fit_cell_norm R m y ell (horizontal (pos x)) ep) ltr_pdivrMr //
    mul1r in hit.
have wide (j : nat) (pj : (0 < j)%N) : N m (horizontal (pos x)-y) <= j%:R*ell.
  apply: le_trans (ltW point) _.
  rewrite -[leLHS]mul1r ler_pM2r //.
  by change ((1%:R:R) <= j%:R); rewrite ler_nat.
split.
- have one := (@aer_fit_cell_plateau R m T0 ell y tp ep chi c0 dc0 K0 wt
    (horizontal (pos x)) (wide 114%N isT)).2.
  by rewrite one mulr1.
have inner : N m (h x) <= 96*rho.
  rewrite (@aer_fit_cell_radius R m T0 ell y tp ep).
  exact (wide 96%N isT).
exact (aer_fit_band_one band inner).
Qed.
End FitCellAnchor.
