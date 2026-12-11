(** Federer (1969), 4.1.31, p. 390:
    if T is representable by integration,
    the ACTUAL original partial orientation
    on a positive oriented current germ
    is defined at every manifold point.
    Compact coordinate localization supplies only
    the local Hausdorff finiteness needed
    in this proof. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import CurrentOpenRestrictionVariation
  ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology InnerNorm InnerMetric InnerNormTopologyAdapters
  InnerOwnNormTopology HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion CurrentOrientationSealed CurrentOpenRestriction
  CurrentOpenRestrictionTransitive CurrentLocalOpenTraceRepresentation
  CurrentOriginalOrientationOpenLocality SubmanifoldPositiveOriginalOrientation
  EuclideanSubmanifoldUP SubmanifoldOpenRestriction
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationOpenRestriction SubmanifoldOrientationPatchRestriction
  SubmanifoldComponentConstancyUP SubmanifoldCompactChartUP
  SubmanifoldCompactChartExistence SubmanifoldCompactChartMeasure
  OpenSubtypeTraceMeasure PartialFunctionUP HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section OrientedGermOriginalOrientation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable C : set X.
Hypothesis hCU : C `<=` U.
Hypothesis hC : @is_euclidean_submanifold R n m 1 C.
Local Notation CT := [the topologicalType of set_type (C : set XT)].
Variable zeta : CT -> VT.
Hypothesis hZeta : @is_submanifold_orienting_field R h2 n m C zeta.
Variable T : @current_space R h2 n U hU m.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Variable r : R.
Hypothesis hR : 0 < r.
Hypothesis hGerm : @is_submanifold_oriented_current_germ R h2 n m U hU C zeta T r.

(** Source for [submanifold_oriented_germ_original_orientation]:
    the actual normalized orientation equals
    the original continuous orienting field
    at EVERY component point, as
    stated in the representability postscript
    of 4.1.31, p. 390.
    All original partial-domain conditions are
    proved locally and transported back to T. *)
Theorem submanifold_oriented_germ_original_orientation (b : CT) :
  partial_function_graph (@CurrentOrientation.value R h2 n m U hU T hT)
    (@open_subtype_inclusion XT C U hCU b) (zeta b).
Proof.
have [W [hW [hWU [hOpenW [hWb [P [hP hEqual]]]]]]] := hGerm b.
pose CW := C `&` W.
pose etaW := @submanifold_orientation_restriction R h2 n m C W zeta.
have hCW : @is_euclidean_submanifold R n m 1 CW :=
  @euclidean_submanifold_open_restriction R n m 1 C W hC hOpenW.
have hEtaW := @submanifold_orientation_restriction_laws R h2 n m C W zeta
  hOpenW hZeta.
have hCWW : CW `<=` W by move=> x hx; exact hx.2.
have hCWb : CW (set_val b) := conj (set_valP b) hWb.
have [T0 [V0 [phi [psi [O [Z [a [rho [Phi [F hPatch]]]]]]]]]] :=
  @submanifold_compact_coordinate_patch_exists R n m W hW CW hCWW hCW
    (set_val b) hCWb.
have hOpenO : @open XT O :=
  (@inner_norm_openP R X (@euclidean_inner_product R n)
    (@euclidean_inner_productP R n) O).1 (compact_coordinate_target_open hPatch).
have hOb : O (set_val b) := compact_coordinate_base hPatch.
have hOW : O `<=` W.
  exact (subset_trans (@subset_closure (inner_metric_space (@euclidean_inner_productP R n)) O)
    (compact_coordinate_target_closure_inside hPatch)).
pose hOU := fun x (hx : O x) => @hWU x (@hOW x hx).
pose hO := fun x (hx : O x) =>
  (@norm_domain_interior_neighbourhood R X NX hNX O x).2
    (open_nbhs_nbhs (conj hOpenO hx)).
pose CO := C `&` O.
pose etaO := @submanifold_orientation_restriction R h2 n m C O zeta.
have hFields : forall
    (q : set_type (CO : set XT)) (w : set_type (CW : set XT)),
    set_val q = set_val w -> etaO q = etaW w.
  move=> q w hSame.
  rewrite /etaO /etaW /submanifold_orientation_restriction.
  congr (zeta _); apply: val_inj; exact hSame.
have [hEtaO hActionO] := @submanifold_orientation_patch_restriction R h2 n m
  W hW C W CW etaW P hC hOpenW (erefl CW) hEtaW hP
  O hO hOW hOW etaO hFields.
have hFinitePatch := @submanifold_compact_chart_finite_patch R n m W CW
  (set_val b) T0 V0 phi psi O Z a rho Phi F hPatch hCW
  O hOpenO (fun _ hx => hx).
have hCarrier : CW `&` O = CO.
  apply/seteqP; split.
  - move=> x [[hCx _] hOx]; exact: conj hCx hOx.
  - move=> x [hCx hOx]; split; last exact hOx.
    exact: conj hCx (@hOW x hOx).
rewrite hCarrier in hFinitePatch.
pose S := @current_open_restriction R h2 n m O U hO hU hOU T.
pose Q := @current_open_restriction R h2 n m O W hO hW hOW P.
have hS : @is_integration_representable_current R h2 n m O hO S :=
  @current_local_open_restriction_representable R h2 n m O U hO hU hOU T hT.
have hLocalEqual : S = r*:Q.
  rewrite /S -(@current_open_restriction_transitive R h2 n m
    O W U hO hW hU hOW hWU hOU T) hEqual.
  exact: linearZ.
pose bO : current_domain R n O := exist _ (set_val b) (mem_set hOb).
pose bCO : set_type (CO : set XT) :=
  exist _ (set_val b) (mem_set (conj (set_valP b) hOb)).
have hCOO : CO `<=` O by move=> x hx; exact hx.2.
have hGraph := @submanifold_positive_original_orientation_at_point R h2 n m
  O hO CO hCOO hFinitePatch.1 hFinitePatch.2 etaO hEtaO Q hActionO
  r hR S hS hLocalEqual bCO bO (erefl _).
have hField : etaO bCO = zeta b.
  rewrite /etaO /submanifold_orientation_restriction.
  congr (zeta _); apply: val_inj; reflexivity.
rewrite hField in hGraph.
have hOriginal := @current_original_orientation_open_locality R h2 n m
  O U hO hU hOU T hT hS bO (zeta b) hGraph.
have hPoint : @current_open_domain_inclusion R n O U hOU bO =
    @open_subtype_inclusion XT C U hCU b.
  apply: val_inj; reflexivity.
by rewrite hPoint in hOriginal.
Qed.
End OrientedGermOriginalOrientation.
