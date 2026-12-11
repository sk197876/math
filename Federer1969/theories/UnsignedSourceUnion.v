(** Federer (1969), 4.1.28(3), p. 385:
    a disjoint union of unsigned compact parameter
    sets gives the sum of their actual Euclidean
    currents. Specialise the already proved finite
    disjoint-current identity of 4.1.23, p. 379,
    without changing its original integral action. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct ExteriorGrading FiniteExteriorPowers
  CurrentSpaces CurrentCharacteristicDensity EuclideanCharacteristicCurrent
  OpenEuclideanCharacteristicCurrent OpenEuclideanCharacteristicFull
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  MeasureUP CharacteristicCurrentFiniteUnion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [unsigned_source_disjoint_union_current]:
    the finite-family identity of 4.1.23 applied
    to the two source pieces used in 4.1.28,
    p. 385. The original measurable sets and
    all zero-dimensional cases are retained. *)
Theorem unsigned_source_disjoint_union_current (R : realType)
    (h2 : (1+1:R)!=0) m (A B : set (R_n R m))
    (hA : measure_measurable (@euclidean_lebesgue_measure R m) A)
    (hB : measure_measurable (@euclidean_lebesgue_measure R m) B)
    (hUnion : measure_measurable (@euclidean_lebesgue_measure R m) (A `|` B)) :
  (forall x, A x -> B x -> False) ->
  @euclidean_characteristic_current R h2 m (A `|` B) hUnion=
    @euclidean_characteristic_current R h2 m A hA+
    @euclidean_characteristic_current R h2 m B hB.
Proof.
move=> hDisjoint.
pose X := R_n R m.
pose Full := fun _ : X => True.
pose hFull := fun (x : X) (_ : True) =>
  norm_full_domain_interior (inner_norm (@euclidean_inner_productP R m)) x.
pose Pieces := fun b : bool => if b then A else B.
have hPieces : forall b, measure_measurable (@euclidean_lebesgue_measure R m) (Pieces b).
  by case; [exact: hA|exact: hB].
have hSets : (\bigcup_b Pieces b)=A `|` B.
  apply/seteqP; split.
  - move=> x [b _ hx]; move: hx; case: b=> hx; [left|right]; exact: hx.
  - move=> x [hx|hx]; [exists true|exists false]; by [].
have hAll : measure_measurable (@euclidean_lebesgue_measure R m) (\bigcup_b Pieces b).
  by rewrite hSets.
have hPairwise : forall b c : bool, b!=c -> forall x, Pieces b x -> Pieces c x -> False.
  move=> [] [] hNe x hx hy;
    first [by move: hNe; rewrite eqxx
          | exact (@hDisjoint x hx hy)
          | exact (@hDisjoint x hy hx)].
have hFinite := @characteristic_current_disjoint_finite_union R h2 m m
  [the finType of (bool : Type)] Pieces hPieces hAll hPairwise
  (e_lambda (@coordinate_basis R m) (ord_tuple m)).
cbn zeta in hFinite.
change (@euclidean_characteristic_current R h2 m (\bigcup_b Pieces b) hAll=
  \sum_b @euclidean_characteristic_current R h2 m (Pieces b) (hPieces b)) in hFinite.
rewrite big_bool /Pieces /= in hFinite.
have hChange := @open_euclidean_characteristic_set_equal R h2 m Full hFull
  (\bigcup_b Pieces b) (A `|` B) hAll hUnion hSets.
rewrite !open_euclidean_characteristic_current_full in hChange.
have hAProof : hPieces true=hA := Prop_irrelevance _ _.
have hBProof : hPieces false=hB := Prop_irrelevance _ _.
rewrite hAProof hBProof in hFinite.
exact: (eq_trans (esym hChange) hFinite).
Qed.
