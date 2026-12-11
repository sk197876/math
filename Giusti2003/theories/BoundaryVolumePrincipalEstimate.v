(** Giusti (2003), Proposition 10.1 and Theorem 10.3, pp. 350–352.
    For the volume term in (10.61), combine (8.5), the frozen
    energy, and the two Schwarz estimates in (10.8)–(10.11). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  Hom HomCompositionDeterminant NormHigherCurveDerivativeUP DifferenceQuotientBasics
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP RadialHolderExtensionPolar
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms Bilinear.
From Giusti2003 Require Import BoundaryPrincipalEnergy BoundaryTestNorm BoundaryVolumeLoad
  BoundaryCoefficientIntegration BoundaryCoefficientDifferenceBound BoundaryPrincipalMoment.
From Giusti2003 Require Import BoundaryPairingSquareBound.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryVolumePrincipalEstimate.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation YT := (inner_metric_space hY).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Local Notation mu := (measure_restrict Leb half).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R n.+1) half).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation MH f := (is_measure_measurable_function mu (partial_function_total (f : E -> HT))).
Local Notation MY f := (is_measure_measurable_function mu (partial_function_total (f : E -> YT))).
Local Notation MR g := (is_measure_measurable_function mu (real_total_integrand g)).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation dotH := (@euclidean_hom_inner_product R n.+1 k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => (`|z|)%R)).
Variables (e : X) (t : R).
Hypotheses (hE : normal e = 0) (he : NX e <= 1) (ht : t != 0).
Variables (A : X -> S_m H R^o 2) (u g : X -> Y) (Du : X -> H) (eta : X -> R^o) (J : X -> Hom X R^o).
Variable K : set X.
Variable L : R.
Hypothesis hA : forall x y, K x -> K y -> (op (A y-A x)%R <= (L*NX (y-x))%:E)%E.
Local Notation Q f := (difference_quotient_dir f e t).
Local Notation B f := (difference_quotient_dir f e (-t)).
Local Notation v := (fun x => (eta x)^+2 *: Q u x).
Local Notation Z := (fun x => hom_comp (@scalar_coefficient_linear_map R Y (Q u x)) (J x)).
Local Notation W := (@giusti_10_1_cutoff_gradient R E H eta (Q Du) Z).
Local Notation V := (@giusti_10_1_squared_cutoff_gradient R E H eta (Q Du) Z).
Local Notation Ashift := (fun x => A (x+t*:e)).
Local Notation a0 x f h := (elliptic_form_value (A x) f h).
Local Notation a1 x f h := (elliptic_form_value (Ashift x) f h).
Local Notation comm := (fun x => elliptic_form_value (Q A x) (Du x) (V x)).
Local Notation cut := (fun x => eta x*:Q Du x).

Theorem giusti_10_3_volume_principal_estimate
    (alpha M w z d0 g0 left right a d b : R) :
  0 < alpha -> 0 <= L -> 0 <= w -> 0 <= z -> 0 <= g0 ->
  (forall x, `|eta x| <= 1) ->
  (forall x, V x <> 0 -> K x /\ K (x+t*:e)) ->
  MH Du -> MH W -> MH Z -> MH V -> MY g ->
  I (SqH Du) d0 -> I (SqH W) (w^+2) -> I (SqH Z) (z^+2) -> I (SqY g) g0 ->
  MR comm -> MR (SqH cut) ->
  (forall cv, I (SqH V) cv ->
    exists ct, MY (B v) /\ I (SqY (B v)) ct /\ ct <= cv) ->
  (forall r, I (fun x => dotY (g x) (B v x)) r -> I (fun x => a0 x (Du x) (B V x)) r) ->
  I (fun x => a0 x (Du x) (V x)) left -> I (fun x => a0 x (Du x) (V (x+(-t)*:e))) right ->
  I (fun x => a1 x (W x) (W x)) a -> I (fun x => a1 x (Z x) (Z x)) d ->
  I (fun x => a1 x (Q Du x) (V x)) b -> alpha*w^+2 <= a -> d <= M*z^+2 ->
  exists h, I (SqH cut) h /\
    h <= 2*((2*M+1)/alpha+1)*z^+2+
      2*((alpha+1)/alpha^+2)*(L*Num.sqrt d0+Num.sqrt g0)^+2.
Proof.
move=> ha hL hw hz hg0 hEta hSupp hDu hWM hZM hVM hg hd0 hW hZ hgI hComm hCut hPsi hWeak
  hLeft hRight haI hdI hbI hCoercive hErr.
pose Bh := @hom_rank_one_base R X Y n.+1 k (@coordinate_basis R n.+1) (@coordinate_basisP R n.+1)
  (@coordinate_basis R k).
have hBh := @hom_rank_one_baseP R X Y n.+1 k (@coordinate_basis R n.+1) (@coordinate_basisP R n.+1)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have [cv [hcv /andP[hCV hVBound]]] :=
  @giusti_10_1_squared_cutoff_test_square_bound R E H dotH hH _ Bh hBh
  mu hm eta (Q Du) Z (w^+2) (z^+2) hEta hWM hZM hVM hW hZ.
have hVBound' : cv <= (w+z)^+2.
  by move: hVBound; rewrite !sqrtr_sqr (ger0_norm hw) (ger0_norm hz).
have [ct [htM [hct hTBound]]] := hPsi cv hcv.
have [r [hr hR]] := @giusti_10_1_volume_load_of_square_bound R E Y dotY hY
  k (@coordinate_basis R k) (@coordinate_basisP R k) mu hm g (B v) g0 ct ((w+z)^+2)
  hg htM hgI hct (le_trans hTBound hVBound').
have hCommPt x : `|comm x| <= L*NH (Du x)*NH (V x).
  case: (eqVneq (V x) 0)=> [h0|/eqP h0].
  - by rewrite h0 (bil0r (elliptic_form_symmetric_bilinear (Q A x)).1)
      inner_norm0 normr0 mulr0.
  have hx := hSupp x h0.
  have h := @giusti_10_1_coefficient_difference_bound R X H NX NH GX GH A K L hA
    x e t (Du x) (V x) hx.1 hx.2 ht.
  have hM := @ler_wpM2l R (L*NH (Du x)) (mulr_ge0 hL (inner_norm_nonnegative hH _)) _ _ he.
  rewrite mulr1 in hM.
  have hN := @ler_wpM2r R _ (inner_norm_nonnegative hH (V x)) _ _ hM.
  have eC : (L*NH (Du x))*NX e*NH (V x) = L*NX e*NH (Du x)*NH (V x) by ring.
  by rewrite eC in hN; exact: le_trans h hN.
have [c [hc hC]] := @giusti_10_1_pairing_from_square_moments R E H dotH hH mu hm
  Du V comm L d0 cv hL hDu hVM hd0 hcv hComm hCommPt.
have hRoot : Num.sqrt cv <= w+z.
  have hSq : (Num.sqrt cv)^+2 <= (w+z)^+2 by rewrite (sqr_sqrtr hCV).
  by rewrite -(ler_sqr (sqrtr_ge0 _) (addr_ge0 hw hz)).
have hCb := le_trans hC (@ler_wpM2l R (L*Num.sqrt d0) (mulr_ge0 hL (sqrtr_ge0 _)) _ _ hRoot).
have hRb : `|r| <= Num.sqrt g0*(w+z) by rewrite sqrtr_sqr (ger0_norm (addr_ge0 hw hz)) in hR.
have hShift := @giusti_10_3_shift_weak_test_coefficient_term R n k e hE t A Du V left right r
  hLeft hRight (hWeak r hr).
exact: (@giusti_10_3_tangential_principal_tested_estimate R E H dotH hH mu hm eta (Q Du) Z Ashift
  comm alpha M w z (L*Num.sqrt d0) (Num.sqrt g0) a d b c r
  ha hbI hdI haI hc hShift hCoercive hErr hCb hRb hW hZ hCut).
Qed.
End BoundaryVolumePrincipalEstimate.
