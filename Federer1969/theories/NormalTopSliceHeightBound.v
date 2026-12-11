(** Federer (1969), 4.5.8, pp. 481-482: for L^n almost all y the
    slice <S,p,y> is representable by integration and the integrals
    ||<S,p,y>||(b_(2^k)(Y_{n+1}) |Y_{n+1}|) are bounded in k; this
    combines normal_top_density_height_bounded for the countable family
    of NormalTopDensityFamily.v (some f_(phi_i)(y) = 1 at each y).
    Supplied proof detail of "gamma(x) = <S,p,x>(Y_{n+1})" (step
    P6'-d of PROGRESS.md). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  EuclideanInnerProduct AlternatingForms CurrentCoefficientNorms
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  NormalisedCurrentSealed NormalCurrentsUP FlatCurrentsUP MeasureUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralBounds
  SummableRealFunctionUP EuclideanLebesgueDimensions LipschitzUP
  MapSliceDefinition MapSliceLocalFlat NormalTopSlab NormalTopSlabForm
  NormalTopSliceBasic
  NormalTopCoefficient NormalTopStatement NormalTopSliceNormal
  NormalTopDensitySup NormalTopDensityFamily.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopSliceHeightBound.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation var m P hP :=
  (@NormalisedCurrent.measure R h2 (n + 1) m setT hU P hP).
Local Notation lnormal S :=
  (@is_locally_normal_current R h2 (n + 1) setT hU n S).
Local Notation Y := (@normal_top_height R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).

Variables (S : C n) (hS : lnormal S).
Hypothesis hRad : @normal_top_radon_hypotheses R h2 n S.
Local Notation hL := (normal_top_locally_flat hS).
Local Notation Zy y := (normal_top_slice hL y).

(** Source for [normal_top_slice_height_bounded]: for L^n almost all
    y, <S,p,y> is representable by integration and
    ||<S,p,y>||(b_(2^k)(Y_{n+1}) |Y_{n+1}|) <= M for all k, in the
    proof of Federer 4.5.8, p. 482 (4.3.2 (2), p. 438, with the family
    phi_i).  Supplied proof detail. *)
Lemma normal_top_slice_height_bounded :
  measure_almost_everywhere Leb [set y | exists hR : rep 0 (Zy y),
    exists M : R, forall k, (measure_upper_integral (var 0 (Zy y) hR)
      (real_total_integrand (fun x : UT =>
        (normal_top_slab_cutoff (2 ^ k) (set_val x) *
          `|Y (set_val x)|)%R)) <= M%:E)%E].
Proof.
have [phi hphi] := @normal_top_density_family R h2 d.
have hC := measure_almost_everywhere_countable hLeb (countableP _)
  (fun i (_ : [set: nat] i) => normal_top_density_height_bounded hS hRad
    (phi i)).
apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_and
  hLeb hC (normal_top_slice_represented hS))) => y [hB hR].
have [i hi] := hphi y.
by exists hR; apply: (hB i I _ hR); rewrite hi oner_neq0.
Qed.

End NormalTopSliceHeightBound.
