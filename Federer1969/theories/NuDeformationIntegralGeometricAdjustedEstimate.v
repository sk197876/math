(** Federer (1969), 4.2.13--14, pp. 410--411, modulo nu in
    4.2.26, p. 431.  The adjusted ordinary homotopy gives a
    common-index modular estimate for the actual projections and
    correction currents. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces CurrentBoundary
  CurrentMassSealed CurrentSupportGeometry SmoothCompactSet MetricClosedBalls
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  AdmissibleDeformationUP AdmissibleDeformationPushforwardValue
  AdmissibleDeformationChainValue AdmissibleDeformationChainRectifiableFull
  AdmissibleDeformationRectifiable AdmissibleDeformationRectifiableIndex
  IntegralGeometricDeformationCore
  FlatChainsModNuSize FlatChainsModNuMass
  NuDeformationIntegralGeometricSupport NuDeformationIntegralGeometricHomotopy
  NuDeformationIntegralGeometricFlatCompare.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricAdjustedEstimate.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation rectIn J p :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull J).
Local Notation Ma p := (@CurrentMass.value R h2 n p Full hFull).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation Fnu J p := (@nu_flat_size R h2 n Full hFull J nu p).
Local Notation Int J := (norm_domain_interior NX (smooth_compact_carrier J)).
Local Notation ball c := (@metric_closed_ball R XT (0 : XT) c).
Variable v : X -> R.
Hypothesis hv : is_admissible_weight v.
Hypothesis hv1 : forall x, v x <= 1.
Variable f : X -> X.
Hypothesis hf : is_admissible_function v f.
Local Notation hid := (@integral_geometric_identity_admissible R n v hv hv1).
Local Notation W := (admissible_domain v).
Local Notation adm p := (@is_admissible_degree_current R h2 n v p).
Local Notation Push p T hT :=
  (@admissible_degree_pushforward R h2 n n v hv f hf p T hT).
Local Notation H p T hT :=
  (@admissible_degree_deformation_chain R h2 n n v hv
    f (fun x : X => x) hf hid p T hT).
Variables D J : Index.
Variable c : R.
Hypothesis hDJ : smooth_compact_carrier D `<=` Int J.
Hypothesis hCJ : ball c `<=` Int J.
Hypothesis hMap : forall x, W x -> smooth_compact_carrier D x ->
  NX (f x) <= c /\ NX x <= c.

(** Source for [nu_deformation_integral_geometric_adjusted_estimate]:
    use the ordinary 4.2.2 homotopy, Federer p. 398, for the
    conjugated retraction of 4.2.13, p. 410; the modular boundary
    adjustment of 4.2.26, p. 423, contributes only the ordinary
    masses of its small correction images. *)
Lemma nu_deformation_integral_geometric_adjusted_estimate j
    (R0 B : C j.+1) (Q A N : C j)
    (hR : adm j.+1 R0) (hB : adm j.+1 B)
    (hQ : adm j Q) (hA : adm j A) (hN : adm j N)
    (hQA : adm j (Q + A))
    (hX : @is_admissible_current R h2 n v j.+1 (R0 - B)) :
  rectIn D j.+1 R0 -> rectIn D j.+1 B ->
  rectIn D j Q -> rectIn D j A -> rectIn D j N ->
  bd j (R0 - B) = Q + A + N *+ nu ->
  (Fnu J j.+1 R0 <=
    ((Ma j.+2 (H j.+1 R0 hR) + Ma j.+2 (H j.+1 B hB)) +
      (Ma j.+1 (H j Q hQ) + Ma j.+1 (H j A hA))) +
      (Mnu j.+1 (Push j.+1 R0 hR) + Ma j.+1 (Push j.+1 B hB)) + Ma j.+1 B)%E.
Proof.
move=> hRR hBR hQR hAR hNR eBd.
have hProjection p (T : C p) (hT : adm p T) :
    rectIn D p T -> rectIn J p (Push p T hT).
  move=> hTR.
  apply: rectifiable_current_interior_index.
    apply: (@admissible_degree_pushforward_rectifiable R h2 n n v hv
      f hf p T hT).
    by exists D.
  move=> y hy; apply: hCJ.
  apply: (@nu_deformation_integral_geometric_push_supported R h2 n v hv
    f hf p T hT c _ y hy).
  move=> x hx hs.
  have hD := @rectifiable_current_support R h2 n p Full hFull D T hTR x hs.
  exact: (@hMap x hx hD).1.
have hHomotopy p (T : C p) (hT : adm p T) :
    rectIn D p T -> rectIn J p.+1 (H p T hT).
  move=> hTR.
  apply: rectifiable_current_interior_index.
    apply: (@admissible_degree_deformation_chain_rectifiable R h2 n n v hv
      f (fun x => x) hf hid p T hT).
    by exists D.
  move=> y hy; apply: hCJ.
  apply: (@nu_deformation_integral_geometric_homotopy_supported R h2 n
    v hv hv1 f hf p T hT c _ y hy).
  move=> x hx hs.
  have hD := @rectifiable_current_support R h2 n p Full hFull D T hTR x hs.
  exact: (@hMap x hx hD).
have hPR := @hProjection j.+1 R0 hR hRR.
have hS : spt j.+1 (Push j.+1 R0 hR) `<=` Int J.
  move=> y hy; apply: hCJ.
  apply: (@nu_deformation_integral_geometric_push_supported R h2 n v hv
    f hf j.+1 R0 hR c _ y hy).
  move=> x hx hs.
  have hD := @rectifiable_current_support R h2 n j.+1 Full hFull D R0
    hRR x hs.
  exact: (@hMap x hx hD).1.
have hPIF := rectifiable_current_is_integral_flat
  (ex_intro _ J hPR).
have hB' : rectIn J j.+1 B.
  apply: rectifiable_current_interior_index; first by exists D.
  move=> x hx; apply: hDJ.
  exact: (@rectifiable_current_support R h2 n j.+1 Full hFull D B hBR x hx).
apply: nu_deformation_integral_geometric_adjusted_flat_bound hPIF hS
  (@hProjection j.+1 B hB hBR) hB' (@hHomotopy j Q hQ hQR)
  (@hHomotopy j A hA hAR) (@hHomotopy j N hN hNR)
  (@hHomotopy j.+1 R0 hR hRR) (@hHomotopy j.+1 B hB hBR) _.
exact: (@nu_deformation_integral_geometric_homotopy_adjusted R h2 n
  v hv hv1 f hf j nu R0 B Q A N hR hB hQ hA hN hQA hX eBd).
Qed.
End NuGeometricAdjustedEstimate.
