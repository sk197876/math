(** MK2, Lemma 6.11, p. 18. The two fixed coefficient
    product rules give all tested weak fluxes of the affine path. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric
  EllipticSymbolOperator EuclideanCoordinateHom FiniteCoordinates NormDifferentialUP SymmetricForms EllipticSystemForms EllipticEnergyComparison EuclideanRankOneInner
  MeasureUP MeasureRestriction TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From GT2001 Require Import SobolevLinearFamilies.
From MK2 Require Import EllipticCoordinates Ellipticity CoefficientPath WeakEllipticFlux.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletPathWeakFlux.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation b0 := (@mk2_6_5_laplacian_form R m k).
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation rank i j := (@euclidean_rank_one_hom R m k (ex i) (ey j)).
Local Notation c a i j l b := (@elliptic_coefficient R m k a i j l b).
Variable U : set T.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U).
Variables p mass : R.
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Hypothesis hMass : mu setT=mass%:E.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation Weak i := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Variables (a : X -> A) (G : X -> H) (W : 'I_m -> 'I_m -> 'I_k -> X -> R).
Variable DA : 'I_m -> 'I_k -> 'I_m -> 'I_k -> X -> Hom X R^o.
Local Notation c0 i j l b := (c b0 i j l b).
Local Notation cd i j l b x := (c (a x-b0) i j l b).
Local Notation gamma l b := (fun x => G x (ex l) b).
Local Notation H0 i l b := (W i l b).
Local Notation term a D i j l b :=
  (fun x => c (a x) i j l b*W i l b x+D i j l b x (ex i)*G x (ex l) b).
Local Notation part a D := (@mk2_6_11_weak_flux_partial R m k a G W D).
Local Notation At t := (@mk2_6_11_path_coefficient R m k a t).

Hypotheses (hG : forall l b, L (gamma l b)) (hW : forall i l b, L (H0 i l b) /\ Weak i (gamma l b) (H0 i l b)).
Hypothesis hDelta : forall i j l b,
  L (fun x => cd i j l b x*gamma l b x) /\
  L (term (fun x => a x-b0) DA i j l b) /\
  Weak i (fun x => cd i j l b x*gamma l b x) (term (fun x => a x-b0) DA i j l b).

Theorem mk2_6_11_fixed_path_weak_flux t i j :
  L (part (At t) (fun i j l b x => t*:DA i j l b x) i j) /\
  Weak i (fun x => elliptic_form_value (At t x) (rank i j) (G x))
    (part (At t) (fun i j l b x => t*:DA i j l b x) i j).
Proof.
suff hProd : forall i j l b,
    L (fun x => c (At t x) i j l b*gamma l b x) /\
    L (term (At t) (fun i j l b x => t*:DA i j l b x) i j l b) /\
    Weak i (fun x => c (At t x) i j l b*gamma l b x)
      (term (At t) (fun i j l b x => t*:DA i j l b x) i j l b).
  exact: (@mk2_6_11_weak_flux_partial_of_products R m k U hU p mass hp hMass0 hMass
    (At t) G W (fun i j l b x => t*:DA i j l b x) hProd i j).2.
move=> i0 j0 l b.
pose cL := c0 i0 j0 l b.
pose f0 := fun x => cL*gamma l b x.
pose w0 := fun x => cL*H0 i0 l b x.
pose f1 := fun x => cd i0 j0 l b x*gamma l b x.
pose w1 := term (fun x => a x-b0) DA i0 j0 l b.
have [hw hWeak] := hW i0 l b.
have [hf1 [hw1 hD1]] := hDelta i0 j0 l b.
have hScale s f w : L f -> L w -> Weak i0 f w ->
  L (fun x => s*f x) /\ L (fun x => s*w x) /\ Weak i0 (fun x => s*f x) (fun x => s*w x).
  move=> hf hw0 hW0.
  split; first exact: (@total_scalar_lp_scale R T mu hm p%:E s _ hf).
  split; first exact: (@total_scalar_lp_scale R T mu hm p%:E s _ hw0).
  exact: (@gt_7_5_weak_derivative_scale R m U hU p mass hp hMass0 hMass 1%N
    (gt_one_coordinate_multiindex i0) s f w hf hw0 hW0).
have [hf0 [hw0 hD0]] := hScale cL (gamma l b) (H0 i0 l b) (hG l b) hw hWeak.
have [hfT [hwT hDT]] := hScale t f1 w1 hf1 hw1 hD1.
have eF : (fun x => c (At t x) i0 j0 l b*gamma l b x) = fun x => f0 x+t*f1 x.
  apply: funext=> x.
  rewrite mk2_6_11_path_entry /f0 /f1 /cL /elliptic_coefficient elliptic_form_value_sub.
  ring.
have eW : term (At t) (fun i j l b x => t*:DA i j l b x) i0 j0 l b = fun x => w0 x+t*w1 x.
  apply: funext=> x.
  change (c (At t x) i0 j0 l b*W i0 l b x+(t*:DA i0 j0 l b x) (ex i0)*G x (ex l) b =
    cL*W i0 l b x+t*(cd i0 j0 l b x*W i0 l b x+DA i0 j0 l b x (ex i0)*G x (ex l) b)).
  rewrite mk2_6_11_path_entry hom_scaleE /cL /elliptic_coefficient elliptic_form_value_sub.
  change (t *: DA i0 j0 l b x (ex i0)) with (t * DA i0 j0 l b x (ex i0)).
  ring.
rewrite eF eW; split; first exact: (@total_scalar_lp_add R T mu hm p%:E _ _ hf0 hfT).
split; first exact: (@total_scalar_lp_add R T mu hm p%:E _ _ hw0 hwT).
exact: (@weak_derivative_add R m U hU 1%N (gt_one_coordinate_multiindex i0) _ _ _ _ hD0 hDT).
Qed.
End DirichletPathWeakFlux.
