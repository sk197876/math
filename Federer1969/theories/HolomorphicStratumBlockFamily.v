(** Federer (1969), 4.2.29, p. 435. The finitely many
    distinct connected components of a functional stratum
    give the original positive holomorphic block currents. *)
From mathcomp Require Import all_boot all_order all_algebra boolp finmap
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  NormDifferentialUP HolomorphicCoordinateNorm ComplexNormUP
  StandardHermitianCoordinates
  ComplexEuclideanCoordinates FunctionalHolomorphicSubmanifoldUP ExteriorGrading
  ExteriorMaps ComplexOrientation HausdorffMeasure MeasureRestriction
  CurrentCoefficientNorms CurrentSpaces CurrentSupportGeometry
  CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  IntegralCurrentClassesUP
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP HolomorphicChainUP
  HolomorphicPairedComponents HolomorphicStratumPositiveCurrent.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [holomorphic_indexed_witnesses]: simultaneous
    dependent choices of oriented block data in Federer 4.2.29,
    p. 435, from the individual original current witnesses. *)
Lemma holomorphic_indexed_witnesses (I : Type) (T : I -> Type)
    (P : forall i, T i -> Prop) :
  (forall i, exists x : T i, @P i x) ->
  exists f : forall i, T i, forall i, @P i (f i).
Proof.
move=> h; exists (fun i => projT1 (cid (h i))).
by move=> i; exact: projT2 (cid (h i)).
Qed.

Section HolomorphicStratumBlockFamily.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation XR := (restricted_space (ComplexScalars.embed R) CX).
Local Notation X := (R_n R (n+n)).
Local Notation hNC := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation CT := (real_norm_metric_space hNC).
Local Notation hB := (@euclidean_inner_productP R (n+n)).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation XI := (inner_metric_space hB).
Local Notation pair := (@complex_real_coordinate_hom R n).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).
Local Notation pre A := (unpair @^-1` A).
Local Notation p := (m+m)%N.
Local Notation HM := (@hausdorff_measure R XT p).
Variable W : set CX.
Hypothesis hW : forall x, pre W x -> norm_domain_interior NX (pre W) x.
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm
  R h2 (n+n) p)).
Local Notation C := (@current_space R h2 (n+n) (pre W) hW p).
Local Notation spt := (@current_support R h2 (n+n) (pre W) hW p).
Local Notation Rect := (@is_locally_rectifiable_current R h2 (n+n) (pre W) hW
  p).
Local Notation Rep := (@is_integration_representable_current R h2 (n+n) p
  (pre W) hW).
Local Notation Positive x := (@positive_complex_vector R CX p
  (@exterior_power_map R X XR (hom_as_linear unpair) p x)).
Local Notation field B z := (@is_submanifold_orienting_field R h2 (n+n) p B z).
Local Notation action B z Q := (@is_submanifold_orientation_current
  R h2 (n+n) p (pre W) hW B z Q).

(** Source for [is_positive_holomorphic_block]: the positive
    orientation of an original functional holomorphic block
    in Federer 4.2.29, p. 435. The carrier is the previously
    defined complex block of 3.4.5 in the actual paired coordinates. *)
Definition is_positive_holomorphic_block (V : set CX) (Q : C) :=
  exists A : set CX, @is_functional_holomorphic_block R n m V A /\
  exists zeta : set_type ((pre A) : set XT) -> VT,
    field (pre A) zeta /\ (forall b, Positive (zeta b)) /\ action (pre A)
  zeta Q.

Variables V S : set CX.
Hypotheses (hVW : V `<=` W) (hS : @is_functional_holomorphic_submanifold R n
  m V S).
Variable E : set X.
Hypotheses (hMass : (HM (pre S) < +oo)%E)
  (hFront : pre V `&` @closure XT (pre S) `<=` (pre S) `|` E)
  (hNull : @hausdorff_measure R XI p.-1 E = 0%E).
Local Notation B a := (@connected_component XT (pre S) a).
Local Notation Pos Q := (@is_holomorphic_chain_positive R n h2 W hW V m Q).
Local Notation BdFree Q := (@holomorphic_chain_boundary_free R n h2 W hW V p Q).
Local Notation var Q hQ := (@CurrentOpenAmbientVariation.value
  R h2 (n+n) p (pre W) hW Q hQ).

(** Source for [holomorphic_stratum_positive_block_family]:
    the positive holomorphic blocks that arise from one
    functional stratum in the local conclusion of Federer
    4.2.29, p. 435. *)
Theorem holomorphic_stratum_positive_block_family :
  finite_set (@connected_component XT (pre S) @` (pre S)) ->
  exists (I : finType) (a : I -> X)
    (zeta : forall i : I, set_type ((B (a i)) : set XT) -> VT)
    (Q : I -> C) (hQ : forall i, Rep (Q i)),
  (forall i, pre S (a i)) /\
  (forall i j x, B (a i) x -> B (a j) x -> i = j) /\
  pre S = (\bigcup_i B (a i)) /\
  forall i, is_positive_holomorphic_block V (Q i) /\ Pos (Q i) /\
    field (B (a i)) (@zeta i) /\ action (B (a i)) (@zeta i) (Q i) /\
    Rect (Q i) /\ spt (Q i) `<=` @closure XT (B (a i)) /\ BdFree (Q i) /\
    var (Q i) (hQ i) = measure_restrict HM (B (a i)).
Proof.
move=> hFin.
pose F := @connected_component XT (pre S) @` (pre S).
have [F' eF] := finite_fsetP.1 hFin.
have eF' : F = [set x | x \in F'] := eF.
have hCentre (i : F') : exists a, pre S a /\ val i = B a.
  have hi : F (val i) by rewrite eF'; exact: valP i.
  by move: hi=> [x hx <-]; exists x.
have [a ha] := choice hCentre.
pose Data (i : F') := {q : {z : set_type ((B (a i)) : set XT) -> VT & C} &
  Rep (projT2 q)}%type.
have hEach (i : F') : exists w : Data i,
    let z := projT1 (projT1 w) in let Q := projT2 (projT1 w) in
    field (B (a i)) z /\ (forall b, Positive (z b)) /\ action (B (a i)) z Q /\
    Rect Q /\ Pos Q /\ spt Q `<=` @closure XT (B (a i)) /\ BdFree Q /\
    var Q (projT2 w) = measure_restrict HM (B (a i)).
  have [z [Q [hQ hLaw]]] := @holomorphic_stratum_positive_current
    R h2 n m W V S hW hVW hS (a i) (ha i).1 E hMass hFront hNull.
  exists (existT _ (existT _ z Q) hQ); exact hLaw.
have [chosen hLaw] := @holomorphic_indexed_witnesses F' Data _ hEach.
pose zeta (i : F') := projT1 (projT1 (chosen i)).
pose Q (i : F') := projT2 (projT1 (chosen i)).
pose hQ (i : F') := projT2 (chosen i).
exists (F' : finType), a, zeta, Q, hQ.
split; first by move=> i; exact: (ha i).1.
split.
- move=> i j x hxi hxj; apply: val_inj.
  by rewrite (ha i).2 (ha j).2 (same_connected_component hxi)
    (same_connected_component hxj).
split.
- apply/seteqP; split=> x.
  + move=> hx.
    have hxF : F (B x) by exists x.
    have hxF' : B x \in F' by move: hxF; rewrite eF'.
    pose i : F' := [` hxF']%fset.
    exists i; first exact I.
    rewrite -(ha i).2.
    exact: (@connected_component_refl XT (pre S) x hx).
  move=> [i _ hi]; exact: (@connected_component_sub XT (pre S) (a i) x hi).
move=> i.
have [hZi [hP [hAct [hR [hPos [hSup [hBd hVar]]]]]]] := hLaw i.
split; last exact (conj hPos (conj hZi (conj hAct (conj hR (conj hSup (conj
  hBd hVar)))))).
pose x := unpair (a i).
pose A := @connected_component CT S x.
have hX : S x := (ha i).1.
have hE : B (a i) = pre A.
  have h := @holomorphic_paired_component R n S x hX.
  have hInv : cancel unpair pair := @complex_from_real_coordinatesK R n.
  by rewrite /x hInv in h.
exists A; split.
- by exists S; split=> //; exists x.
have hWitness : exists z : set_type ((B (a i)) : set XT) -> VT,
    field (B (a i)) z /\ (forall b, Positive (z b)) /\ action (B (a i)) z (Q i).
  exists (zeta i); exact (conj hZi (conj hP hAct)).
by rewrite hE in hWitness.
Qed.
End HolomorphicStratumBlockFamily.
