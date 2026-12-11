(** Federer (1969), 4.1.31, p. 390:
    the literal action is the negative
    distributional transverse derivative of the actual
    horizontal segment, with its two signed
    point-vector endpoint terms. Only preceding
    public current operations are used. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom Bilinear RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorPowers AlternatingPairing CurrentSpaces CurrentPointEvaluation
  CurrentDirectionalDerivative PointMultivectorCurrentUP PointMultivectorCurrentSealed
  OrientedSegmentCurrentUP OrientedSegmentCurrentSealed ConvexMetricSegment
  LebesgueScalarMeasure MeasureSubsetIntegral SummableRealFunctionUP
  PlanarNonflatGeometry PlanarNonflatCurrentUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section PlanarNonflatAction.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation X := (R_n R 2%N).
Local Notation U := (fun _ : X => True).
Local Notation hU := (@planar_nonflat_domain_open R).
Local Notation C := (@current_space R h2 2%N U hU 1%N).
Local Notation DT := (@current_test_space R h2 2%N U hU 1%N).
Local Notation ev := (@current_test_value R h2 2%N U hU 1%N).
Local Notation action := (@current_value R h2 2%N U hU 1%N).
Local Notation e1 := (@planar_nonflat_first_vector R).
Local Notation e2 := (@planar_nonflat_second_vector R).
Local Notation v1 := (exterior_first_inclusion X e1).
Local Notation v2 := (exterior_first_inclusion X e2).
Local Notation S := (@OrientedSegmentCurrent.value R h2 2%N U hU 0 e1
  (fun (t : R) (_ : t \in `[0,1]%R) => Logic.I)).
Local Notation A := (@PointMultivectorCurrent.value R h2 2%N 1%N U hU e1 Logic.I v2).
Local Notation B := (@PointMultivectorCurrent.value R h2 2%N 1%N U hU 0 Logic.I v2).
Local Notation D2 := (@current_test_directional_derivative R h2 2%N 1%N U hU e2).
Local Notation derivative := (@current_directional_derivative R h2 2%N 1%N U hU e2).
Local Notation candidate := ((-derivative S-A+B)%R).

(** Source for [planar_nonflat_derivative_candidate_laws]:
    continuity is already guaranteed by the
    genuine current derivative, point currents and
    current algebra. Their original action gives
    exactly the printed derivative integral.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_derivative_candidate_laws :
  @is_planar_nonflat_current R h2 candidate.
Proof.
move=> phi.
pose E := @current_point_evaluation R h2 2%N 1%N U hU phi.
have hValue : action candidate phi=
    action S (D2 phi)-pairing v2 (ev phi e1)+pairing v2 (ev phi 0).
  change (E candidate=action S (D2 phi)-pairing v2 (ev phi e1)+pairing v2 (ev phi 0)).
  rewrite (linD (hom_linear E)) (linB (hom_linear E)) linearN.
  change (-action (derivative S) phi-action A phi+action B phi=
    action S (D2 phi)-pairing v2 (ev phi e1)+pairing v2 (ev phi 0)).
  by rewrite current_directional_derivative_evaluation opprK
    (@PointMultivectorCurrent.laws R h2 2%N 1%N U hU e1 Logic.I v2 phi)
    (@PointMultivectorCurrent.laws R h2 2%N 1%N U hU 0 Logic.I v2 phi).
have hOriginal := @OrientedSegmentCurrent.laws R h2 2%N U hU 0 e1
  (fun (t : R) (_ : t \in `[0,1]%R) => Logic.I) (D2 phi).
have hAxis (t : R) : metric_segment_point (0 : X) e1 t=@planar_nonflat_axis_point R t.
  by rewrite /metric_segment_point subr0 add0r.
have hSpeed : exterior_first_inclusion X (e1-0)=v1 by rewrite subr0.
have hIntegrand : (fun t:R => pairing (exterior_first_inclusion X (e1-0))
    (ev (D2 phi) (metric_segment_point (0:X) e1 t)))=
    (fun t:R => pairing v1 (ev (D2 phi) (@planar_nonflat_axis_point R t))).
  apply: funext=> t; by rewrite hAxis hSpeed.
change (is_measure_subset_integral (@lebesgue_scalar_measure R) `[0,1]
  (real_total_integrand (fun t:R => pairing (exterior_first_inclusion X (e1-0))
    (ev (D2 phi) (metric_segment_point (0:X) e1 t))))
  (action S (D2 phi))%:E) in hOriginal.
rewrite hIntegrand in hOriginal.
change (is_measure_subset_integral (@lebesgue_scalar_measure R) `[0,1]
  (real_total_integrand (fun t => pairing v1 (ev (D2 phi) (@planar_nonflat_axis_point R t))))
  (action S (D2 phi))%:E) in hOriginal.
have hCancel : action candidate phi+pairing v2 (ev phi e1)-pairing v2 (ev phi 0)=
    action S (D2 phi).
  rewrite hValue; ring.
by rewrite hCancel.
Qed.

(** Source for [planar_nonflat_current_derivative_formula]:
    every independent candidate is the same
    actual segment derivative with the original
    endpoint signs. No selected witness or
    hidden current construction is unfolded.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_derivative_formula (T : C) :
  @is_planar_nonflat_current R h2 T -> T=candidate.
Proof.
move=> hT; exact: (@planar_nonflat_current_unique R h2 T candidate hT
  planar_nonflat_derivative_candidate_laws).
Qed.
End PlanarNonflatAction.
