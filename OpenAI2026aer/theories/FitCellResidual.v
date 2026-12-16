(** OpenAI (2026), Lemma 7.1. The corrected integral from the physical prior graph *)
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
From Federer Require Import ComplexScalarUP ComplexScalarSealed ComplexScalarLaws
  ComplexScalarCoordinateBounds CircularTrigonometryUP CircularTrigonometrySealed.
From OpenAI2026aer Require Import FitCutoffs FitIntegratedSeries FitMeasure
  FitWiener FitCharacter FitCellScale FitBump.
From Federer Require Import NormDifferentialUP NormClassOneUP NormRegularity
  RadonCompactRestriction RadonBorelRegularity.
From OpenAI2026aer Require Import FitAlgebra FitMomentCarrier FitConjugate FitVector FitGraphDisplacement
  FitCylinder FailureWindow.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitCellResidual.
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
Local Notation cylinder r := (@aer_cylinder R m l a p q r).
Local Notation cut r := (measure_restrict mu (cylinder r)).
Local Notation coord y ell z := (ell^-1 *: (horizontal z-y)).
Local Notation delta f z := (vertical z-f (horizontal z)).
Variable Q : nat.

Variables (r ell : R) (y : E m).
Local Notation mass := (@aer_fit_patch_mass R m l p q a U V Q r).
Local Notation half := (1/2:R).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pi (inc z)).

Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation re := (@ComplexScalars.re R).
Local Notation val0 := (@aer_fit_function R m).
Local Notation coeff := ({ffun 'I_m -> int} -> C).
Local Notation q0 := ((m+2)%:Z).
Local Notation W := (@aer_fit_wiener R m).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation sub a0 b0 := (fun k => a0 k-b0 k).

Local Notation vec := (@aer_fit_vector R m l).
Local Notation star := (@aer_fit_conjugate R m).
Local Notation field := ('I_l -> coeff).
Variables (T0 : R) (c : E m -> R) (z : coeff) (B : R)
  (f : E m -> E l) (F G0 : field) (H : field) (u : coeff)
  (A size : R) (D : set (X n)).
Local Notation part := (pos @^-1` D).
Local Notation bundle := (measure_restrict V part).
Local Notation t := (T0*ell).
Local Notation scale := ((t^+m)^-1).
Local Notation h := (fun x : L => (coord y t (pos x) : X m)).
Local Notation update := (fun x => f x+t *: (vec G0 (t^-1 *: (x-y)) : E l)).
Local Notation old := (@aer_fit_displacement R n m p a y t l q (f y) (vec F)).
Local Notation v := (fun x : L => old (pos x)).
Local Notation w := (fun x : L => scale*c (h x)).
Local Notation action := (@aer_fit_measure_action R L bundle).
Local Notation integrated := (@aer_fit_integrated R m L action h).
Local Notation v0 := (fun x : L => (t^-1 *: delta update (pos x) : E l)).
Local Notation height j := (fun x : L => emb (scale*re (val0 z (h x))*v0 x j)).
Hypotheses (var : allard_local_varifold V) (dp : 0 < T0) (ep : 0 < ell)
  (inside : forall x, D x -> N m (coord y t x) <= size)
  (repr : forall z0, N m z0 <= size -> f (y+t *: z0) = f y+t *: (vec F z0 : E l))
  (zc : W q0 z B) (rz : star z = z)
  (plateau : forall x, val0 z x != 0 -> scale*c x = scale)
  (gc : forall j, W q0 (G0 j) A) (rg : forall j, star (G0 j) = G0 j)
  (src : integrated (fun x => emb (w x)) u)
  (first : forall j, integrated (fun x => emb (w x)*emb (v x j)) (H j)).


(** Source for [aer_fit_cell_residual]: blueprint eq:ce:moment.
    The displacement of the new fit is obtained by
    subtracting the Fourier correction from the old
    displacement on the restricted bundle. *)
Theorem aer_fit_cell_residual j :
  integrated (height j) (mul z (sub (H j) (mul (G0 j) u))).
Proof.
have hm := measure_restrict_is_measure var.1 part.
have carried : bundle (~` part) = 0%E.
  have nil : part `&` (~` part) = set0.
    by apply/seteqP; split=> x // [in0 no]; exact (no in0).
  by rewrite /measure_restrict nil (measure_empty var.1).
have tp := mulr_gt0 dp ep.
have same x (dx : part x) : v x-vec G0 (h x) = v0 x.
  have val := @repr (h x) (@inside (pos x) dx).
  rewrite (@aer_fit_cell_position R m T0 ell y dp ep (horizontal (pos x))).1 in val.
  have old0 : v x = t^-1 *: delta f (pos x).
    rewrite val opprD addrA scalerDr scalerN scalerA mulVf ?(gt_eqF tp) // scale1r.
    by [].
  have shift : delta update (pos x) = delta f (pos x)-t *: (vec G0 (h x) : E l).
    by rewrite opprD addrA.
  by rewrite old0 shift (scalerBr t^-1 _ (t *: _)) scalerA (mulVf (lt0r_neq0 tp)) scale1r.
exact (@aer_fit_moment_carrier R L m l bundle hm h w v u H part carried G0 z A B
  scale v0 src first gc rg zc rz (fun x => @plateau (h x)) same j).
Qed.
End FitCellResidual.
