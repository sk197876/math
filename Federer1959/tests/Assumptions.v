(** Federer (1959), 4.1 and 4.8(2), nearest-point displacements. *)
From Federer1959 Require Import NearestPointDisplacements.
Print Assumptions federer1959_unique_nearest.
Print Assumptions federer1959_unp.
Print Assumptions federer1959_unique_displacements.
Print Assumptions federer1959_nearest_displacements.
Print Assumptions federer1959_distance_attained.
Print Assumptions federer1959_nearest_displacementsP.
Print Assumptions federer1959_unique_displacementsP.
Print Assumptions federer1959_displacement_square.
Print Assumptions federer1959_displacement_convex_gap.
Print Assumptions federer1959_displacement_weak_halfspace.
Print Assumptions federer1959_displacement_strict_halfspace.
Print Assumptions federer1959_nearest_displacements_convex.
Print Assumptions federer1959_unique_displacements_convex.
From Federer1959 Require Import NearestPointNormal.
Print Assumptions federer1959_nearest_displacement_normal.
Print Assumptions federer1959_4_8_2_nearest_displacements.
Print Assumptions federer1959_nearest_point_normal.

(** Federer (1959), 4.1, the distance and reach. *)
From Federer1959 Require Import ReachDefinition.
Print Assumptions federer1959_distance.
Print Assumptions federer1959_reach_at.
Print Assumptions federer1959_reach.
Print Assumptions federer1959_distance_upper.
Print Assumptions federer1959_distance_nearest.
Print Assumptions federer1959_reach_lower.
Print Assumptions federer1959_reach_unique.

(** Federer (1959), 4.2, closedness of a set of positive reach. *)
From Federer1959 Require Import PositiveReachClosed.
Print Assumptions federer1959_4_2_positive_reach_closed.

(** Federer (1959), 4.8(1), the Lipschitz bound for distance. *)
From Federer1959 Require Import DistanceLipschitz.
Print Assumptions federer1959_4_8_1_distance_finite.
Print Assumptions federer1959_4_8_1_distance_lipschitz.

(** Federer (1959), 4.8(4), continuity of the nearest-point map. *)
From Federer1959 Require Import NearestPointContinuity.
Print Assumptions federer1959_nearest_point_specification.
Print Assumptions federer1959_4_8_4_nearest_point_continuous_at.
Print Assumptions federer1959_4_8_4_nearest_point_continuous.

(** Federer (1959), 4.8(5), the squared-distance and distance differentials. *)
From Federer1959 Require Import NearestDistanceSquareDifferential NearestDistanceGradient
  NearestDistanceClassOne.
Print Assumptions federer1959_4_8_5_distance_square_differential.
Print Assumptions federer1959_distance_gradient_norm.
Print Assumptions federer1959_4_8_5_distance_differential.
Print Assumptions federer1959_4_8_5_square_class_one.
Print Assumptions federer1959_4_8_5_distance_class_one_off_set.

(** Federer (1959), 4.8(6), the endpoint of a nearest-point ray. *)
From Federer1959 Require Import UnitGradientBallAscent NearestRayStep NearestRayEndpoint.
Print Assumptions federer1959_unit_gradient_ball_ascent.
Print Assumptions federer1959_nearest_ray_local_step.
Print Assumptions federer1959_ray_endpoint_nearest.
Print Assumptions federer1959_4_8_6_ray_endpoint.

(** Federer (1959), 4.8(7), the secant estimate at a nearest point. *)
From Federer1959 Require Import NearestRayContinuation NearestRaySecantBound.
Print Assumptions federer1959_reach_at_interior.
Print Assumptions federer1959_ray_endpoint_ge_reach.
Print Assumptions federer1959_nearest_ray_to_reach.
Print Assumptions federer1959_nearest_ray_through_interior.
Print Assumptions federer1959_4_8_7_nearest_secant_bound.
Print Assumptions federer1959_4_8_7_infinite_reach_secant.

(** Federer (1959), 4.8(10), the lower directional distance limit. *)
From Federer1959 Require Import TangentConeDistanceLimit.
Print Assumptions federer1959_fine_distance_upper.
Print Assumptions federer1959_4_8_10_tangent_distance_liminf.

(** Federer (1959), 4.8(11), the directional limit on the dual cone. *)
From Federer1959 Require Import NearestNormalExtendedPoint NearestNormalSecantEstimate PolarDirectionalDistance.
Print Assumptions federer1959_nearby_normal_extension.
Print Assumptions federer1959_normal_displacement_secant_bound.
Print Assumptions federer1959_4_8_11_polar_directional_distance.

(** Federer (1959), 4.8(12) and the supporting convex-cone identity of 4.16. *)
From Federer1959 Require Import DualConeProjection RealisedNormalCone RealisedNormalConeConvex NormalConeRealisation.
Print Assumptions federer1959_dual_cone_bipolar.
Print Assumptions federer1959_4_16_dual_cone_distance.
Print Assumptions federer1959_realised_normal_direction.
Print Assumptions federer1959_realised_normal_convex.
Print Assumptions federer1959_4_8_12_normal_and_tangent.
Print Assumptions federer1959_4_8_12_normal_generators.
Print Assumptions federer1959_4_8_12_normal_ray.

(** Federer (1959), 4.17, reach from the short-secant inequality. *)
From Federer1959 Require Import ReachSecantLower.
Print Assumptions federer1959_4_17_reach_lower.

(** Federer (1959), 4.18, the tangent-secant criterion and reciprocal reach. *)
From Federer1959 Require Import ReachSecantCriterion ReachSecantSupremum.
Print Assumptions federer1959_reach_normal_dot_bound.
Print Assumptions federer1959_4_18_reach_secant_criterion.
Print Assumptions federer1959_4_18_reach_reciprocal.

(** Federer (1959), 4.8(13), the normal graph and its inverse. *)
From Federer1959 Require Import NearestPointNormalGraph.
Print Assumptions federer1959_nearest_normal_graph_blocks.
Print Assumptions federer1959_nearest_normal_graph_adds.
Print Assumptions federer1959_nearest_normal_graph_member.
Print Assumptions federer1959_nearest_normal_graph_continuous.
Print Assumptions federer1959_4_8_13_nearest_normal_graph.

From Federer1959 Require Import ReachIsometry.
Print Assumptions federer1959_nearest_isometry.
Print Assumptions federer1959_unp_isometry.
Print Assumptions federer1959_reach_at_isometry.
Print Assumptions federer1959_reach_isometry.
