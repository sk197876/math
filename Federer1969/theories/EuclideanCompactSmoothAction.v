(** Federer (1969), 4.1.32, p. 393: compute
    literal affine convex-cell images from the original
    restricted Euclidean current. Its smooth extension is
    the same original coordinate integral on the compact
    region, by the preceding actual compact cutoff and
    test-action laws of 4.1.1 and 4.1.8. The
    smooth form need not itself be a test.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct ExteriorGrading FiniteExteriorPowers AlternatingForms AlternatingPairing
  CurrentSpaces CurrentCoefficientNorms CurrentCompactSmoothValue CurrentCompactSmoothAgreement
  SmoothCompactSet SmoothTestSpaces SmoothTestEvaluation SmoothCutoffReplacement
  EuclideanCharacteristicRestriction EuclideanRestrictedCompactSupport
  EuclideanLebesgueDimensions PartialFunctionUP PartialZeroExtension
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureSubsetIntegral
  SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EuclideanCompactSmoothAction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation Y:=(A_m X R^o n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation NY:=(@current_form_comass R h2 n n).
Local Notation hNY:=(@current_form_comass_real_norm R h2 n n).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation E:=(@current_smooth_space R h2 n Full hFull n).
Local Notation ev:=(@current_smooth_value R h2 n Full hFull n).
Local Notation hE:=(@current_smooth_space_laws R h2 n Full hFull n).
Local Notation top:=(e_lambda (@coordinate_basis R n) (ord_tuple n)).
Variable W:set X.
Hypothesis hW:measure_measurable (@euclidean_lebesgue_measure R n) W.
Hypothesis hCompact:@compact (real_norm_metric_space hNX) W.
Local Notation T:=(@euclidean_fundamental_restricted_current R h2 n W hW).
Hypothesis hT:@compact (real_norm_metric_space hNX)
  (@current_support R h2 n Full hFull n T).

(** Source for [euclidean_compact_smooth_subset_action]: the
    original compact smooth extension of E^m restricted W
    has exactly its coordinate-oriented integral over W,
    supporting the orientation changes in 4.1.32, p. 393.
    Every original compactness and measurable witness, empty
    W, arbitrary smooth form and degree zero remain. *)
Theorem euclidean_compact_smooth_subset_action (phi:E):
  is_measure_subset_integral (@euclidean_lebesgue_measure R n) W
    (real_total_integrand (fun x:X=>pairing top (ev phi x)))
    (@current_compact_smooth_value R h2 n n Full hFull T hT phi)%:E.
Proof.
pose K:=@Build_smooth_compact_set R X NX hNX Full W (fun _ _=>Logic.I) hCompact.
pose Q:=@smooth_cutoff_replacement R X Y NX NY hNX hNY n
  (@coordinate_basis R n) (@coordinate_basisP R n) Full hFull E ev hE K.
have[Z [hZ [hWZ [hZFull hAgree]]]]:=
  @smooth_cutoff_replacement_agrees_near_compact R X Y NX NY hNX hNY n
    (@coordinate_basis R n) (@coordinate_basisP R n) Full hFull E ev hE K.
pose psi:=Q phi.
have hSupport:@current_support R h2 n Full hFull n T `<=` Z.
  exact:subset_trans (@compact_euclidean_restricted_support R h2 n W hW hCompact) hWZ.
have hValue:=@current_compact_near_support_smooth_value R h2 n n Full hFull
  T hT phi psi Z hZ hSupport
  (fun x hx=>esym (hAgree phi x hx)).
have hIntegral:=@euclidean_fundamental_restricted_action R h2 n W hW psi.
rewrite -hValue in hIntegral.
apply:(@measure_integral_graph_equivalent R X (@euclidean_lebesgue_measure R n)
  _ _ _ _ hIntegral)=>x y.
case:(pselect (W x))=>hx.
- rewrite !partial_function_zero_extension_on // !real_total_integrand_graph.
  have hPoint:@current_test_value R h2 n Full hFull n psi x=ev phi x.
    exact:hAgree phi x (hWZ x hx).
  by rewrite hPoint.
- by rewrite !partial_function_zero_extension_off.
Qed.
End EuclideanCompactSmoothAction.
