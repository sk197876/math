(** Federer (1969), 4.2.29, p. 435. In degree zero an
    original locally rectifiable current agrees near each
    point with an integer multiple of the scalar unit point
    current. Use the actual finite integer action of 4.1.24. *)
From mathcomp Require Import all_boot all_order all_algebra boolp finmap
  classical_sets cardinality reals topology.
From Federer Require Import Hom Bilinear GrassmannAbbreviations
  EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness NormDifferentialUP
  AlternatingForms AlternatingZero CurrentSpaces CurrentDirac
  CurrentEvaluation CurrentPointEvaluation
  CurrentSupportGeometry CurrentSupportAgreement CurrentTestValueLaws
  CurrentTestSupportValueZero CurrentNeighbourhoodCutoff SmoothCompactSet
  IntegralCurrentClassesUP RectifiableZeroPolyhedral
  IntegralPolyhedralZeroPointAction FiniteIntegerPointActionUP
  VitaliNonmeasurableSet.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocallyRectifiableZeroPoint.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation C := (@current_space R h2 n W hW 0%N).
Local Notation DT := (@current_test_space R h2 n W hW 0%N).
Local Notation spt := (@current_support R h2 n W hW 0%N).
Local Notation tSpt := (@current_test_support R h2 n 0%N W hW).
Local Notation action := (@current_value R h2 n W hW 0%N).
Local Notation ev := (@current_test_value R h2 n W hW 0%N).
Local Notation coeff phi x := (zero_form_value (ev phi x)).

(** Source for [locally_rectifiable_zero_near_dirac]: the
    integer coefficient on a point block in Federer 4.2.29,
    p. 435, from the original degree-zero rectifiability in
    4.1.24, p. 381. *)
Theorem locally_rectifiable_zero_near_dirac (T : C) (a : X) (V : set X) :
  @is_locally_rectifiable_current R h2 n W hW 0%N T ->
  @open XT V -> V a -> V `<=` W ->
  exists (O : set X) (k : int), @open XT O /\ O a /\ O `<=` V /\
    spt (T - k%:~R *: @dirac_current R h2 n W hW a) `<=` W `\` O.
Proof.
move=> hTR hV haV hVW.
have haW := @hVW a haV.
have [P [[K hP] hNear]] := @hTR a haW.
have [A [hA [haA [hAW hAgree]]]] :=
  @current_agreement_near_point R h2 n 0%N W hW T P a haW hNear.
have hPoly := (@rectifiable_zero_polyhedral_iff R h2 n W hW K P).1 hP.
have [F [hFK hAct]] := @integral_polyhedral_zero_finite_integer_point_action
  R h2 n W hW K P hPoly.
pose Bad : set XT := [set x | x \in F /\ x <> a].
have hBad : @closed XT Bad.
  apply: (@accessible_finite_set_closed XT).1.
  - exact: hausdorff_accessible (@metric_hausdorff R XT).
  apply: sub_finite_set (finite_fset F).
  by move=> x [hx _].
pose O := (V `&` A) `\` Bad.
have hO : @open XT O := openI (openI hV hA) (closed_openC hBad).
have haO : O a.
  split; first exact: conj haV haA.
  by move=> [_ h]; exact: h (erefl _).
have hOV : O `<=` V by move=> x [[h _] _].
have hOW : O `<=` W := subset_trans hOV hVW.
pose K0 := @smooth_compact_singleton R X NX hNX W a haW.
have hKO : smooth_compact_carrier K0 `<=` O by move=> x ->.
have [psi [hPsi [L [hL [hKL [_ hOne]]]]]] :=
  @current_neighbourhood_scalar_cutoff R h2 n W hW K0 O hO hKO hOW.
have hUnit : coeff psi a = 1.
  by rewrite (hOne a (hKL a (erefl a))) zero_formK.
have hOff (phi : DT) : tSpt phi `<=` O -> forall x, x \in F -> x <> a -> ev
  phi x = 0.
  move=> hPhi x hx hXA.
  have hNot : ~ O x by move=> h; exact: h.2 (conj hx hXA).
  exact: (@current_test_value_outside_support_bound R h2 n 0%N W hW phi O
    hPhi x hNot).
have hInt : @real_integers R (action P psi).
  apply: (@finite_integer_point_action_integrality R h2 n W hW F P hAct psi).
  move=> x hx; case: (pselect (x = a))=> [-> | hX].
  - by rewrite hUnit; exists 1%Z; rewrite mulr1z.
  by rewrite (hOff psi hPsi x hx hX) /zero_form_value form_zeroE; exists 0%Z;
  rewrite mulr0z.
have [k hk] := hInt.
exists O, k; split=> //; split=> //; split=> //.
apply: (@current_support_difference_agreement R h2 n 0%N W hW
  T (k%:~R *: @dirac_current R h2 n W hW a) O hO).
move=> phi hPhi.
have hTest : tSpt phi `<=` A by move=> x hx; exact: (@hPhi x hx).1.2.
pose d := coeff phi a.
have hPVal : action P phi = action P (d *: psi).
  apply: (@finite_integer_point_action_locality R h2 n W hW F P hAct).
  move=> x hx; rewrite (@current_test_scale_value R h2 n 0%N W hW d psi x)
    /zero_form_value form_scaleE.
  change (coeff phi x = d * coeff psi x).
  case: (pselect (x = a))=> [-> | hX].
  - by rewrite hUnit /= mulr1.
  by rewrite (hOff phi hPhi x hx hX) (hOff psi hPsi x hx hX)
    /zero_form_value form_zeroE mulr0.
rewrite (hAgree phi hTest) hPVal (linZ (hom_linear (action P))).
rewrite (current_value_scale (k%:~R) (@dirac_current R h2 n W hW a) phi).
rewrite dirac_current_evaluation.
change (d * action P psi = k%:~R * d).
by rewrite hk mulrC.
Qed.
End LocallyRectifiableZeroPoint.
