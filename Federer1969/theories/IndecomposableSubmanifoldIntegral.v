(** Federer (1969), 4.2.25, p. 421, assertion (e), first conclusion:
    "if B is a connected m dimensional submanifold of class 1 of R^n,
    zeta is an m-vectorfield orienting B and the current
    (H^m restricted to B) wedge zeta is normal, then this current is
    integral".

    Proof, by 4.1.31(1), p. 389, and 4.2.16(2), p. 413.  Let T be the
    current.  Then B c spt T (IndecomposableSubmanifoldOrientation.v)
    and spt T is compact.  The proof of 4.1.31(1) applied with the
    compact set K = spt T, which contains B, gives T in R_{m,L}(R^n)
    for a compact L: the field equal to zeta on B cap K = B and to 0
    elsewhere is the orienting field itself.  Hence T in R_{m,K'}(R^n)
    for a closed ball K' containing L, a compact Lipschitz
    neighbourhood retract, and M(boundary T) < oo because T is normal.
    By 4.2.16(2), T in I_{m,K'}(R^n).  The connectedness of B is not
    needed for this conclusion. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentCoefficientNorms
  CurrentSpaces CurrentEvaluation CurrentBoundary CurrentBoundarySupport
  CurrentMassSealed
  CurrentSupportGeometry SmoothCompactSet EuclideanSubmanifoldUP
  SubmanifoldOrientationUP SubmanifoldOrientationExtension
  SubmanifoldOrientationCompactField SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationAmbientAction CurrentRectifiableFieldUP
  CurrentRectifiableSourceUP CurrentRectifiableSourceExistence
  CurrentRectifiableSourceLocalAgreement
  CurrentIntegerSimpleDensityRectifiable IntegralCurrentClassesUP
  HausdorffMeasure InnerOwnNormTopology NormalCurrentsUP
  CompactRepresentedCurrentMass CurrentWholeSupportClosed
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableNeighbourhoodRetract
  LipschitzNeighbourhoodRetractUP BoundaryRectifiabilityLocalReplacement
  IntegralClosureBall IntegralClosureStatements IntegralClosureUnconditional
  IndecomposableSubmanifoldPart IndecomposableSubmanifoldOrientation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableSubmanifoldIntegral.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd p T := (@current_boundary R h2 n p Full hFull T).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation VT :=
  (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Local Notation H := (@hausdorff_measure R XT m).
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Variable zeta : BT -> VT.
Hypothesis hB : @is_euclidean_submanifold R n m 1 B.
Hypothesis hZeta : @is_submanifold_orienting_field R h2 n m B zeta.
Hypothesis hFinite :
  forall K : set XT, compact K -> K `<=` Full -> (H (B `&` K) < +oo)%E.
Variable T : C m.
Hypothesis hT :
  @is_submanifold_orientation_current R h2 n m Full hFull B zeta T.
Hypothesis hNormal : @is_normal_current R h2 n Full hFull m T.

(** Source for [submanifold_orientation_rectifiable]: Federer
    4.1.31(1), p. 389, "(H^m restricted to B) wedge zeta in
    R_m^loc(U)", with the proof on p. 389 applied to the compact set
    spt T, which contains B: T in R_m(R^n).  Supporting lemma for
    4.2.25(e), p. 421. *)
Lemma submanifold_orientation_rectifiable :
  @is_rectifiable_current R h2 n Full hFull m T.
Proof.
have hSub := submanifold_orientation_support_contains hB hZeta hFinite hT.
pose K := @Build_smooth_compact_set R X NX hNX Full (spt m T)
  (fun _ _ => I) hNormal.2.
have hBK : B `<=` smooth_compact_carrier K := hSub.
have hFin : (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m
    (B `&` smooth_compact_carrier K) < +oo)%E.
  rewrite -inner_own_norm_hausdorff.
  exact: (@hFinite _ (smooth_compact_is_compact K)
    (smooth_compact_in_domain K)).
have [xi [hXi [hXiOn [hXiOff hInteger]]]] :=
  @submanifold_orientation_compact_field R h2 n m Full B zeta K hB hZeta hFin.
have [S hS] :=
  @current_rectifiable_source_exists R h2 n m Full hFull K xi hXi.
have [L hRect] := @current_integer_simple_density_rectifiable
  R h2 n m Full hFull K xi S hXi hS hInteger.
have [g [hOn [hOff _]]] :=
  @submanifold_orientation_measurable_extension R h2 n m B zeta hB hZeta.
have hAmbient := @submanifold_orientation_current_ambient_action
  R h2 n m Full hFull B zeta g T hB hOn hOff hT.
have hField y (_ : Full y) : g y = xi y.
  case: (pselect (B y))=> hBY.
  - pose b : BT := exist _ y (mem_set hBY).
    exact (eq_trans (hOn b) (esym (hXiOn b (hBK y hBY)))).
  - exact (eq_trans (hOff y hBY)
      (esym (hXiOff y (fun hy : (B `&` smooth_compact_carrier K) y =>
        hBY hy.1)))).
have hAgree := @current_rectifiable_source_local_agreement R h2 n m
  Full Full hFull g xi T S hAmbient hS hField.
have -> : T = S.
  apply: (@current_values_extensional R h2 n m Full hFull)=> phi.
  exact: hAgree phi (fun _ _ => I).
by exists L.
Qed.

(** Source for [submanifold_orientation_integral]: Federer 4.2.25,
    p. 421, assertion (e): the normal current (H^m restricted to B)
    wedge zeta is integral, by 4.1.31(1), p. 389, and 4.2.16(2),
    p. 413, "R_{m+1,K}(R^n) cap {S : M(boundary S) < oo} =
    I_{m+1,K}(R^n)", with K a closed ball.  Supporting lemma. *)
Lemma submanifold_orientation_integral :
  @is_integral_current R h2 n Full hFull m T.
Proof.
have [L hL] := submanifold_orientation_rectifiable.
have [c [hc [hLc _]]] := integral_closure_common_ball L L.
pose K := @closed_ball_index R n 0 c.
have hK := @integral_closure_ball_retract R n 0 c hc.
have hRK : @is_rectifiable_current_supported_in R h2 n m Full hFull K T.
  apply/(@rectifiable_neighbourhood_retract_index R h2 n Full hFull K hK m T).
  split; first by exists L.
  move=> x hx; apply: hLc.
  exact: (@rectifiable_current_support R h2 n m Full hFull L T hL x hx).
have hbd : (M j (bd j T) < +oo)%E.
  have [[_ hbr] hcpt] := hNormal.
  apply: (@compact_represented_current_finite_mass R h2 n j Full hFull _ hbr).
  apply: (subclosed_compact _ hcpt).
    exact: (@current_whole_support_closed R h2 n j hFull).
  exact: (@current_boundary_support_subset R h2 n j Full hFull T).
exists K.
exact: ((@federer_4_2_16_2_unconditional R h2 n j K hK T).1 (conj hRK hbd)).
Qed.
End IndecomposableSubmanifoldIntegral.
