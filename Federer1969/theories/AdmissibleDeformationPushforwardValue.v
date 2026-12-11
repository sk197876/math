(** Federer (1969), 4.2.2, p. 397: the definition
      f_{#u}T = lim_{r->0+} f#(T restricted to U_r) in F_m(R^k)
    and the estimates
      M[f#(T restricted to U_s) - f#(T restricted to U_r)]
        <= integral over {s < u <= r} of u^-m d||T||    (r > s > 0),
      M(f_{#u}T) <= ||T||(u^-m).
    Divergence: Federer integrates over {u < r}; the set
    U_s - U_r = {s < u <= r} also contains {u = r}, and the printed bound
    fails when ||T||{u = r} > 0 (T a point mass at a point with u = r,
    m = 0).  It holds whenever ||T||{u = r} = 0, hence for all but
    countably many r, and the limit is unaffected. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormOpenDomainLaws SmoothCompactSet MetricClosedBalls
  EuclideanNormClosedBalls CurrentDomain
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassSealed NormalCurrentsUP FlatCurrentsUP
  CurrentMeasurableRestriction CurrentSlicesUP MeasureUP MeasureBasic
  MeasureDensity SummableRealFunctionUP AdmissibleDeformationUP
  AdmissibleDeformationImage AdmissibleDeformationLimit
  AdmissibleDeformationPushforward.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationPushforwardValue.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY :=
  (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation UT := (current_domain R n Full).
Local Notation C := (fun p => @current_space R h2 n Full hFull p).
Local Notation D := (fun p => @current_space R h2 k FullY hFullY p).
Local Notation MY := (fun p => @CurrentMass.value R h2 k p FullY hFullY).
Local Notation U u r := (@current_slice_strict_superlevel R n Full u r).
Local Notation Tr u hu m T hT r :=
  (@current_measurable_restriction R h2 n m Full hFull T hT.1.1.1 (U u r)
    (@current_slice_strict_superlevel_measurable R h2 n Full hFull u
      (@admissible_weight_continuous R n u hu) m T hT.1.1.1 r)).

(** Source for [admissible_degree_pushforward]: f_{#u}T =
    lim_{r->0+} f#(T restricted to U_r) of Federer 4.2.2, p. 397, for
    T in N_m(R^n) with ||T||{u = 0} = 0 and ||T||(u^-m) < oo. *)
Definition admissible_degree_pushforward (u : X -> R)
    (hu : is_admissible_weight u) (f : X -> Y)
    (hf : is_admissible_function u f) (m : nat) (T : C m)
    (hT : is_admissible_degree_current u T) : D m :=
  admissible_limit
    (fun r => @admissible_image R h2 n k u hu f hf m (Tr u hu m T hT r)).

(** Source for [admissible_pushforward]: f_{#u}T for an m dimensional
    u admissible current T, Federer 4.2.2, p. 397. *)
Definition admissible_pushforward (u : X -> R) (hu : is_admissible_weight u)
    (f : X -> Y) (hf : is_admissible_function u f) (m : nat) (T : C m)
    (hT : is_admissible_current u T) : D m :=
  admissible_degree_pushforward hu hf (admissible_current_degree hT).

Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Variable f : X -> Y.
Hypothesis hf : is_admissible_function u f.
Variable m : nat.
Variable T : C m.
Hypothesis hT : is_admissible_degree_current u T.
Local Notation mu :=
  (@NormalisedCurrent.measure R h2 n m Full hFull T hT.1.1.1).
Local Notation image := (@admissible_image R h2 n k u hu f hf m).

(** Source for [admissible_degree_pushforward_limit]: f_{#u}T is the
    mass limit of f#(T restricted to U_r) as r -> 0+, it is a flat chain
    with compact support, and M(f_{#u}T) <= ||T||(u^-m), Federer 4.2.2,
    p. 397. *)
Theorem admissible_degree_pushforward_limit :
  [/\ is_admissible_limit (fun r => image (Tr u hu m T hT r))
      (admissible_degree_pushforward hu hf hT),
    @is_flat_current R h2 k m FullY hFullY
      (admissible_degree_pushforward hu hf hT) &
    (MY m (admissible_degree_pushforward hu hf hT) <=
      admissible_weight_integral u hT.1.1.1 m)%E].
Proof.
have [c hc] := admissible_image_ball hf hT.
have [S [hSflat hSlim]] := @admissible_image_limit_exists R h2 n k u hu f hf m T
  hT c hc.
have hEq : admissible_degree_pushforward hu hf hT = S.
  exact: admissible_limit_eq hSlim.
rewrite hEq; split=> //; first by exists (@Build_smooth_compact_set R Y NY
  (inner_norm_real_norm (@euclidean_inner_productP R k)) FullY
  (metric_closed_ball (0 : real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R k))) c) (fun _ _ => I)
  (@euclidean_norm_closed_ball_compact R k 0 c)).
apply: (admissible_limit_mass_bound hSlim ltr01)=> r hr _.
have [hTot _] := @admissible_density_total R h2 n u m T hT.
pose hm := @admissible_density_measure R h2 n u hu m T hT.
rewrite -hTot.
apply: le_trans (@admissible_restriction_image_mass R h2 n k u hu f hf m T hT
  (U u r) (@current_slice_strict_superlevel_measurable R h2 n Full hFull u
    (@admissible_weight_continuous R n u hu) m T hT.1.1.1 r) r hr
  (@subset_refl _ _)) _.
exact: (measure_mono hm (@subsetT _ _)).
Qed.
End AdmissibleDeformationPushforwardValue.
